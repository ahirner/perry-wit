//! The text of a `Date`, which the time library writes: ISO 8601 for `toISOString` and JSON,
//! and the forms of `toString` and its relatives.

use core::ptr::null_mut;

#[link(wasm_import_module = "__perry_helper")]
unsafe extern "C" {
    fn time_date_iso(ms: f64, out: *mut u8, capacity: u32) -> u64;
    fn time_date_text(
        ms: f64,
        form: u32,
        names: *const u8,
        names_length: u32,
        zone: *const u8,
        zone_length: u32,
        out: *mut u8,
        capacity: u32,
    ) -> u64;
}

/// The text that `write` writes given a buffer and its capacity, or `None` when it fails.
fn written(write: impl FnOnce(*mut u8, u32) -> u64) -> Option<*mut u8> {
    let mut text = [0; 80];
    let result = write(text.as_mut_ptr(), text.len() as u32);
    let length = result as u32 as usize;
    (result >> 32 == 0).then(|| crate::runtime::from_bytes(text.get(..length).unwrap_or_default()))
}

/// The ISO 8601 text of `date`, or `None` for an invalid date.
pub(crate) fn iso(date: *const f64) -> Option<*mut u8> {
    written(|out, capacity| unsafe { time_date_iso(*date, out, capacity) })
}

/// `text`, or the RangeError of a date without a time value.
fn valid(text: Option<*mut u8>) -> *mut u8 {
    text.unwrap_or_else(|| {
        perry_rt_sys::raise_static!(crate::runtime::RANGE_ERROR, "Invalid time value");
        null_mut()
    })
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_date_json(date: *const f64) -> *mut u8 {
    iso(date).unwrap_or_default()
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_date_iso(date: *const f64) -> *mut u8 {
    valid(iso(date))
}

/// `Date.prototype.toString` of `date` with `form` 0, `toDateString` with 1, `toTimeString` with
/// 2 and `toUTCString` with 3, showing the `names` of weekdays and months and the `zone` that
/// `builtins.ts` passes, so that only a program that formats dates holds them.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_date_text(
    date: *const f64,
    form: f64,
    names: *mut u8,
    zone: *mut u8,
) -> *mut u8 {
    let [names, zone] = [names, zone].map(|text| unsafe { crate::runtime::bytes(text) });
    valid(written(|out, capacity| unsafe {
        let (names_length, zone_length) = (names.len() as u32, zone.len() as u32);
        time_date_text(
            *date,
            form as u32,
            names.as_ptr(),
            names_length,
            zone.as_ptr(),
            zone_length,
            out,
            capacity,
        )
    }))
}
