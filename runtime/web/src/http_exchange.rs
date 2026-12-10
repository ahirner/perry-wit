//! Outgoing request and incoming response body transfers for `fetch`.
use crate::{
    alloc,
    headers::wasi::fields_drop,
    readable::{Readable, body_stream, complete},
};

/// Canonical result areas have their payload at byte 8.
pub(crate) const RESULT_SIZE: u32 = 40;

macro_rules! canonical_signatures {
    ($abi:literal) => {
        type WriteFuture = unsafe extern $abi fn(u32, *const u8) -> u32;
        type ReadFuture = unsafe extern $abi fn(u32, *mut u8) -> u32;
        type Cancel = unsafe extern $abi fn(u32) -> u32;
        type DropHandle = unsafe extern $abi fn(u32);
    };
}
#[cfg(target_arch = "wasm32")]
canonical_signatures!("C");
#[cfg(not(target_arch = "wasm32"))]
canonical_signatures!("Rust");

perry_rt_sys::wasm_imports! { "wasi:http/types@0.3.0";
    #[link_name = "[future-new-0][static]response.consume-body"]
    fn outcome_new() -> u64;
    #[link_name = "[static]response.consume-body"]
    fn consume_body(message: u32, outcome: u32, result: *mut u32);
    #[link_name = "[async-lower][stream-write-0][static]request.new"]
    fn contents_write(stream: u32, data: *const u8, len: u32) -> u32;
    #[link_name = "[stream-cancel-write-0][static]request.new"]
    fn contents_cancel(stream: u32) -> u32;
    #[link_name = "[stream-drop-writable-0][static]request.new"]
    fn contents_drop(stream: u32);
    #[link_name = "[async-lower][future-write-1][static]request.new"]
    fn trailers_write(future: u32, value: *const u8) -> u32;
    #[link_name = "[future-cancel-write-1][static]request.new"]
    fn trailers_cancel(future: u32) -> u32;
    #[link_name = "[future-drop-writable-1][static]request.new"]
    fn trailers_drop(future: u32);
    #[link_name = "[async-lower][future-write-0][static]response.consume-body"]
    fn outcome_write(future: u32, value: *const u8) -> u32;
    #[link_name = "[future-cancel-write-0][static]response.consume-body"]
    fn outcome_cancel(future: u32) -> u32;
    #[link_name = "[future-drop-writable-0][static]response.consume-body"]
    fn outcome_drop(future: u32);
    #[link_name = "[async-lower][future-read-2][static]response.consume-body"]
    fn end_read(future: u32, result: *mut u8) -> u32;
    #[link_name = "[future-cancel-read-2][static]response.consume-body"]
    fn end_cancel(future: u32) -> u32;
    #[link_name = "[future-drop-readable-2][static]response.consume-body"]
    fn end_drop(future: u32);
    #[link_name = "[async-lower][future-read-2][static]request.new"]
    fn transmit_read(future: u32, result: *mut u8) -> u32;
    #[link_name = "[future-cancel-read-2][static]request.new"]
    fn transmit_cancel(future: u32) -> u32;
    #[link_name = "[future-drop-readable-2][static]request.new"]
    fn transmit_drop(future: u32);
}

#[derive(Default)]
struct Waitable {
    handle: u32,
    blocked: bool,
}

impl Waitable {
    fn new(handle: u32) -> Self {
        Self {
            handle,
            blocked: false,
        }
    }

    fn wait(&mut self, code: u32) -> bool {
        self.blocked = code == perry_rt_sys::BLOCKED;
        if self.blocked {
            perry_rt_sys::join(self.handle);
        }
        self.blocked
    }

    fn write(&mut self, value: *const u8, write: WriteFuture, drop: DropHandle) {
        if self.handle != 0 {
            // SAFETY: the exchange retains the value until completion or cancellation acknowledgement.
            let code = unsafe { write(self.handle, value) };
            if !self.wait(code) {
                self.finish(drop);
            }
        }
    }

    fn read(&mut self, result: *mut u8, read: ReadFuture) -> bool {
        // SAFETY: the exchange owns this readable end and retains the result area.
        let code = unsafe { read(self.handle, result) };
        !self.wait(code)
    }

    fn finish(&mut self, drop: DropHandle) {
        perry_rt_sys::unjoin(self.handle);
        self.release(drop);
    }

    fn cancel(&mut self, cancel: Cancel, drop: DropHandle) {
        if self.handle != 0 {
            perry_rt_sys::unjoin(self.handle);
            if self.blocked {
                // SAFETY: acknowledge cancellation before releasing the handle or its storage.
                unsafe { perry_rt_sys::acknowledged(|| cancel(self.handle)) };
            }
            self.release(drop);
        }
    }

    fn release(&mut self, drop: DropHandle) {
        // SAFETY: the exchange owns this idle, unjoined handle.
        unsafe { drop(self.handle) };
        *self = Self::default();
    }
}

/// Handles are zero when absent. The containing pinned operation traces all five pointers.
pub(crate) struct Exchange {
    contents: Waitable,
    pub(crate) data: *const u8,
    left: u32,
    trailers: Waitable,
    end: Waitable,
    outcome: Waitable,
    pub(crate) body: *mut Readable,
    transmit: Waitable,
    pub(crate) ended: *mut u8,
    pub(crate) transmitted: *mut u8,
    pub(crate) zero: *mut u8,
}

impl Exchange {
    pub(crate) fn new() -> Self {
        let zero = alloc(RESULT_SIZE);
        // SAFETY: a fresh result area.
        unsafe { core::ptr::write_bytes(zero, 0, RESULT_SIZE as usize) };
        Self {
            contents: Waitable::default(),
            data: core::ptr::null(),
            left: 0,
            trailers: Waitable::default(),
            end: Waitable::default(),
            outcome: Waitable::default(),
            body: core::ptr::null_mut(),
            transmit: Waitable::default(),
            ended: alloc(RESULT_SIZE),
            transmitted: alloc(RESULT_SIZE),
            zero,
        }
    }

    pub(crate) fn write(&mut self, contents: u32, trailers: u32, transmit: u32, data: &[u8]) {
        self.contents = Waitable::new(contents);
        self.data = data.as_ptr();
        self.left = data.len() as u32;
        self.trailers = Waitable::new(trailers);
        self.transmit = Waitable::new(transmit);
        self.write_contents();
        self.trailers
            .write(self.zero, trailers_write, trailers_drop);
        if self.transmit.read(self.transmitted, transmit_read) {
            self.transmit.finish(transmit_drop);
        }
    }

    pub(crate) fn receive(&mut self, message: u32) {
        let mut ends = [0u32; 2];
        // SAFETY: the caller transfers the incoming message; the result area is fresh.
        let outcome = unsafe {
            let outcome = outcome_new();
            consume_body(message, outcome as u32, ends.as_mut_ptr());
            outcome
        };
        self.outcome = Waitable::new((outcome >> 32) as u32);
        self.body = body_stream(ends[0]);
        self.end = Waitable::new(ends[1]);
    }

    /// Report consumption before reading trailers so the host pipes the body after the outcome.
    pub(crate) fn read(&mut self) {
        self.outcome.write(self.zero, outcome_write, outcome_drop);
        if self.end.read(self.ended, end_read) {
            self.ended();
        }
    }

    pub(crate) fn busy(&self) -> bool {
        self.contents.handle != 0
            || self.trailers.handle != 0
            || self.transmit.handle != 0
            || self.end.handle != 0
            || self.outcome.handle != 0
    }

    fn write_contents(&mut self) {
        while self.contents.handle != 0 {
            if self.left == 0 {
                self.contents.finish(contents_drop);
                return;
            }
            // SAFETY: the body lives in the task region until the write completes.
            let code = unsafe { contents_write(self.contents.handle, self.data, self.left) };
            if self.contents.wait(code) {
                return;
            }
            self.contents_written(code);
        }
    }

    fn contents_written(&mut self, code: u32) {
        let count = code >> 4;
        // SAFETY: within the body.
        self.data = unsafe { self.data.add(count as usize) };
        self.left -= count;
        if code & 0xF != 0 {
            self.left = 0;
        }
    }

    fn ended(&mut self) {
        // SAFETY: the read wrote `result<option<trailers>, error-code>`.
        let (failed, some, trailers) = unsafe {
            (
                *self.ended != 0,
                *self.ended.add(8) != 0,
                *(self.ended.add(12) as *const u32),
            )
        };
        if !failed && some {
            // SAFETY: trailers handed to this exchange.
            unsafe { fields_drop(trailers) };
        }
        self.end.finish(end_drop);
        complete(self.body, !failed);
    }

    pub(crate) fn cancel_writes(&mut self) {
        self.contents.cancel(contents_cancel, contents_drop);
        self.trailers.cancel(trailers_cancel, trailers_drop);
    }

    pub(crate) fn event(&mut self, event: u32, handle: u32, code: u32) -> bool {
        if handle == 0 {
            return false;
        }
        match event {
            perry_rt_sys::EVENT_STREAM_WRITE if self.contents.handle == handle => {
                self.contents.blocked = false;
                self.contents_written(code);
                self.write_contents();
            }
            perry_rt_sys::EVENT_FUTURE_WRITE if self.trailers.handle == handle => {
                self.trailers.finish(trailers_drop)
            }
            perry_rt_sys::EVENT_FUTURE_WRITE if self.outcome.handle == handle => {
                self.outcome.finish(outcome_drop)
            }
            perry_rt_sys::EVENT_FUTURE_READ if self.end.handle == handle => self.ended(),
            perry_rt_sys::EVENT_FUTURE_READ if self.transmit.handle == handle => {
                self.transmit.finish(transmit_drop)
            }
            _ => return false,
        }
        true
    }

    pub(crate) fn close(&mut self) {
        self.cancel_writes();
        self.end.cancel(end_cancel, end_drop);
        self.outcome.cancel(outcome_cancel, outcome_drop);
        self.transmit.cancel(transmit_cancel, transmit_drop);
    }
}
