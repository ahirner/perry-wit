//! Byte scans shared by the instance runtime and standard libraries.

pub const fn is_continuation(byte: u8) -> bool {
    byte & 0xc0 == 0x80
}

/// Compact scalar counter for minimal runtime components and constant text.
pub const fn scalars_length(bytes: &[u8]) -> u32 {
    let mut scalars = 0;
    let mut rest = bytes;
    while let [byte, tail @ ..] = rest {
        scalars += !is_continuation(*byte) as u32;
        rest = tail;
    }
    scalars
}

/// Static UTF-8 text with its scalar count, built by [static_text!](crate::static_text).
#[derive(Clone, Copy)]
pub struct StaticText {
    text: &'static str,
    scalars: u32,
}

impl StaticText {
    pub const fn new(text: &'static str) -> Self {
        Self {
            text,
            scalars: scalars_length(text.as_bytes()),
        }
    }

    pub const fn as_str(self) -> &'static str {
        self.text
    }

    pub const fn scalar_len(self) -> u32 {
        self.scalars
    }
}

/// [StaticText] for a constant string, counted when the runtime is compiled.
#[macro_export]
macro_rules! static_text {
    ($text:expr) => {
        const { $crate::utf8::StaticText::new($text) }
    };
}

// The guest linker supplies one compact table per reachable artifact. Both native and
// WASI builds of the compiler resolve the same rows locally.
macro_rules! linked_text {
    ($loader:ident, $feature:literal, $offset:ty, $rows:ident, $item:ident => $text:expr) => {
        const fn source_text(index: usize) -> &'static str {
            let $item = $rows[index];
            $text
        }

        const TEXT_BYTES: usize = {
            let (mut bytes, mut row) = (0, 0);
            while row < $rows.len() {
                bytes += source_text(row).len();
                row += 1;
            }
            assert!(bytes <= <$offset>::MAX as usize);
            bytes
        };

        #[repr(C)]
        struct Table {
            text: [u8; TEXT_BYTES],
            ends: [$offset; $rows.len() + 1],
        }

        #[cfg(all(target_arch = "wasm32", target_os = "unknown", not(feature = $feature)))]
        #[link(wasm_import_module = "__perry_helper")]
        unsafe extern "C" {
            fn $loader() -> *const Table;
        }

        #[cfg(any(not(all(target_arch = "wasm32", target_os = "unknown")), feature = $feature))]
        #[cfg_attr(all(target_arch = "wasm32", target_os = "unknown"), unsafe(no_mangle))]
        unsafe extern "C" fn $loader() -> *const Table {
            static TABLE: Table = {
                let mut text = [0; TEXT_BYTES];
                let mut ends = [0; $rows.len() + 1];
                let mut row = 0;
                while row < $rows.len() {
                    let bytes = source_text(row).as_bytes();
                    let start = ends[row] as usize;
                    let (_, free) = text.split_at_mut(start);
                    free.split_at_mut(bytes.len()).0.copy_from_slice(bytes);
                    ends[row + 1] = (start + bytes.len()) as $offset;
                    row += 1;
                }
                Table { text, ends }
            };
            &TABLE
        }

        /// Requires a row in the source table.
        unsafe fn table_text(row: usize) -> &'static str {
            // SAFETY: the linker supplies the same immutable table. Adjacent offsets
            // delimit the original UTF-8 bytes of each source row.
            unsafe {
                let Table { text, ends } = &*$loader();
                let start = usize::from(*ends.get_unchecked(row));
                let end = usize::from(*ends.get_unchecked(row + 1));
                core::str::from_utf8_unchecked(text.get_unchecked(start..end))
            }
        }
    };
}
pub(crate) use linked_text;

/// Eight-byte scalar counter for bulk UTF-8 input and output.
pub fn scalars_length_wide(bytes: &[u8]) -> u32 {
    let (words, tail) = bytes.as_chunks::<8>();
    let mut continuations = 0;
    for word in words {
        let word = u64::from_le_bytes(*word);
        continuations += (word & !(word << 1) & 0x8080_8080_8080_8080).count_ones();
    }
    continuations += tail.iter().filter(|&&byte| is_continuation(byte)).count() as u32;
    bytes.len() as u32 - continuations
}
