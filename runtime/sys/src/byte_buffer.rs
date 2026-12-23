//! Mutable byte storage shared by views. Transfer detaches the old buffer in constant time,
//! and each access checks its owner before reading the payload.
use core::ptr;

#[repr(C)]
pub struct ByteBuffer {
    pub data: *mut u8,
    pub len: u32,
    pub detached: bool,
}

impl ByteBuffer {
    pub fn detach(&mut self) {
        self.data = ptr::null_mut();
        self.len = 0;
        self.detached = true;
    }

    #[inline]
    pub fn require_attached(&self) -> bool {
        if self.detached {
            crate::raise_static!(crate::TYPE_ERROR, "Cannot use a detached ArrayBuffer");
            false
        } else {
            true
        }
    }
}

/// Cached view bounds and a shared, detachable owner. The owner and the property storage are
/// the traced fields. An attached view's byte offset is `data - owner.data`, which keeps a
/// view in 16 bytes.
#[repr(C)]
pub struct Bytes {
    pub len: u32,
    pub data: *mut u8,
    pub owner: *mut ByteBuffer,
    /// The view's own properties and prototype, such as a `Uint8Array` subclass instance's;
    /// null until a program sets one.
    pub properties: *mut u8,
}

impl Bytes {
    /// # Safety
    /// The view and its owner must remain live during the returned borrow.
    pub unsafe fn attached_view<'a>(view: *mut u8) -> Option<&'a Self> {
        let view = unsafe { &*view.cast::<Self>() };
        unsafe { &*view.owner }.require_attached().then_some(view)
    }

    /// # Safety
    /// The owner is live for this view's lifetime.
    pub unsafe fn detached(&self) -> bool {
        unsafe { (*self.owner).detached }
    }

    /// The view's start within its owner.
    ///
    /// # Safety
    /// The owner is live and attached.
    pub unsafe fn offset(&self) -> u32 {
        // Views and their owners stay within the 32-bit wasm address space.
        unsafe { self.data.offset_from_unsigned((*self.owner).data) as u32 }
    }
}

/// A new buffer owner over an allocation or a borrowed canonical payload.
pub fn bytes_view(len: u32, data: *mut u8) -> *mut u8 {
    let owner = object!(ByteBuffer; data);
    // SAFETY: freshly allocated owner; callers retain borrowed storage through acknowledgement.
    unsafe {
        owner.write(ByteBuffer {
            data,
            len,
            detached: false,
        });
        buffer_view(owner, 0, len)
    }
}

/// # Safety
/// The attached buffer contains `offset + len` initialized bytes.
pub unsafe fn buffer_view(owner: *mut ByteBuffer, offset: u32, len: u32) -> *mut u8 {
    let view = object!(Bytes; owner, properties);
    unsafe {
        view.write(Bytes {
            len,
            data: (*owner).data.wrapping_add(offset as usize),
            owner,
            properties: ptr::null_mut(),
        });
    }
    view.cast()
}

/// A view retaining its source's owner.
///
/// # Safety
/// `source` is attached and `offset + len` is within its length.
pub unsafe fn bytes_subview(source: *mut u8, offset: u32, len: u32) -> *mut u8 {
    unsafe {
        let source = &*source.cast::<Bytes>();
        let view = buffer_view(source.owner, source.offset() + offset, len);
        // A subclass instance's view shares its prototype, as `subarray` creates one through
        // the receiver's constructor. That constructor itself does not run.
        if !source.properties.is_null() {
            let prototype = crate::json::pointer(source.properties, crate::json::PROTOTYPE_OFFSET);
            if !prototype.is_null() {
                (*view.cast::<Bytes>()).properties = crate::json::object::new_object(prototype);
            }
        }
        view
    }
}

/// Transfer ownership of an attached view's buffer in place, preserving view bounds.
///
/// # Safety
/// `source` is a live attached byte view.
pub unsafe fn bytes_transfer(source: *mut u8) -> *mut u8 {
    unsafe {
        let source = &*source.cast::<Bytes>();
        let offset = source.offset();
        let owner = &mut *source.owner;
        let result = bytes_view(owner.len, owner.data);
        let result = &mut *result.cast::<Bytes>();
        result.data = result.data.wrapping_add(offset as usize);
        result.len = source.len;
        owner.detach();
        (result as *mut Bytes).cast()
    }
}

/// Refresh cached bounds before canonical lowering. Detached views lower as empty byte lists.
///
/// # Safety
/// `view` is a live byte view.
pub unsafe fn normalize_bytes(view: *mut u8) -> *mut u8 {
    unsafe {
        let value = &mut *view.cast::<Bytes>();
        if value.detached() {
            value.len = 0;
            value.data = ptr::NonNull::<u8>::dangling().as_ptr();
        }
    }
    view
}

/// The initialized bytes of an attached view, or an empty slice for a detached view.
///
/// # Safety
/// `view` and its owner stay live and unmodified while the slice is used.
pub unsafe fn view_bytes(view: *mut u8) -> &'static [u8] {
    unsafe {
        let view = &*view.cast::<Bytes>();
        if view.len == 0 || view.detached() {
            return &[];
        }
        core::slice::from_raw_parts(view.data, view.len as usize)
    }
}
