//! Checked time-codec ABI. Values occupy 16 bytes, and results pack status above length.
//! Instant stores little-endian i128 epoch nanoseconds. PlainDateTime stores an i32
//! epoch day, four padding bytes, and u64 nanoseconds within that day.
//! Status codes are 0 for success, 1 for syntax, 2 for range, 3 for annotation, 4 for capacity,
//! 5 for unsupported Date format, and 6 for memory/overlap.
//! Scalar accessors write eight bytes on success and use the same status convention.

use crate::{Error, Instant, PlainDateTime, UtcOffset};

use codes::{DatePart, DurationPart, Overflow, Unit};
use perry_rt_sys::layout::time as codes;

use memory::GuestRange;
use perry_rt_sys::guest_memory as memory;

#[repr(C)]
#[derive(Default)]
struct SystemInstant {
    seconds: i64,
    nanoseconds: u32,
}

#[repr(C)]
#[derive(Default)]
struct WasiOption<T> {
    tag: u8,
    value: T,
}

#[link(wasm_import_module = "wasi:clocks/system-clock@0.3.0")]
unsafe extern "C" {
    #[link_name = "now"]
    fn system_now(result: *mut SystemInstant);
}

#[link(wasm_import_module = "wasi:clocks/timezone@0.3.0")]
unsafe extern "C" {
    #[link_name = "utc-offset"]
    fn utc_offset(seconds: i64, nanoseconds: u32, result: *mut WasiOption<i64>);
    #[link_name = "iana-id"]
    fn iana_id(result: *mut WasiOption<[u32; 2]>);
}

impl SystemInstant {
    fn now() -> Self {
        let mut instant = Self::default();
        unsafe { system_now(&mut instant) };
        instant
    }

    fn instant(&self) -> Result<Instant, Error> {
        Instant::from_epoch_nanoseconds(
            i128::from(self.seconds) * 1_000_000_000 + i128::from(self.nanoseconds),
        )
    }

    /// The host's offset at this instant, or UTC when the host reports none.
    fn host_offset(&self) -> Result<UtcOffset, Error> {
        let mut offset = WasiOption::default();
        // SAFETY: WASI import writing `option<s64>`.
        unsafe { utc_offset(self.seconds, self.nanoseconds, &mut offset) };
        if offset.tag == 0 {
            return Ok(UtcOffset::UTC);
        }
        UtcOffset::from_nanoseconds(offset.value)
    }

    fn plain(&self, offset: UtcOffset, date_only: bool) -> Result<PlainDateTime, Error> {
        let local = self.instant()?.to_plain(offset)?;
        Ok(if date_only { local.date_only() } else { local })
    }
}

/// The host's IANA time zone identifier, pinned until dropped.
struct HostZoneId {
    data: *mut u8,
    len: u32,
}

impl HostZoneId {
    fn get() -> Option<Self> {
        let mut result = WasiOption::<[u32; 2]>::default();
        // SAFETY: WASI import writing `option<string>`.
        unsafe { iana_id(&mut result) };
        if result.tag == 0 {
            return None;
        }
        let [data, len] = result.value;
        let id = Self {
            data: data as *mut u8,
            len,
        };
        (id.len != 0).then_some(id)
    }

    fn bytes(&self) -> &[u8] {
        // SAFETY: `get()` guarantees `len != 0` and the host lowered `len` UTF-8 bytes at `data`.
        unsafe { core::slice::from_raw_parts(self.data, self.len as usize) }
    }
}

impl Drop for HostZoneId {
    fn drop(&mut self) {
        // SAFETY: `data` came from the canonical allocator.
        unsafe { perry_rt_sys::release_canonical(self.data) };
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn time_date_now() -> f64 {
    let instant = SystemInstant::now();
    instant.seconds as f64 * 1000.0 + f64::from(instant.nanoseconds / 1_000_000)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn time_now_zone_id() -> *mut u8 {
    match HostZoneId::get() {
        // SAFETY: valid UTF-8 from the host, adopted before the pin is released.
        Some(id) => unsafe { perry_rt_sys::adopt(id.data, id.len) },
        None => perry_rt_sys::from_static(perry_rt_sys::static_text!("UTC")),
    }
}

macro_rules! guest_entries {
    ($($name:ident($($arg:ident: $ty:ty),* $(,)?) => $body:expr;)*) => {$(
        /// # Safety
        /// Input/output ranges must be guest-owned, disjoint, and outside library stack/data.
        #[unsafe(no_mangle)]
        pub(crate) unsafe extern "C" fn $name($($arg: $ty),*) -> u64 {
            // SAFETY: forwarded guest ownership contract; ranges and overlap are checked.
            unsafe { $body }
        }
    )*};
}

guest_entries! {
    time_now_instant(output: u32) => store([], output, |[]| SystemInstant::now().instant());
    time_now_plain_local(date_only: u32, output: u32) => store([], output, |[]| {
        let now = SystemInstant::now();
        now.plain(now.host_offset()?, date_only != 0)
    });
    time_now_plain_in_zone(input: u32, length: u32, date_only: u32, output: u32) => store(
        [(input, length)], output, |[zone]| {
            let offset = crate::parse::fixed_zone_offset(zone)?;
            SystemInstant::now().plain(offset, date_only != 0)
        },
    );
    // Also accepts the host's own `iana-id`, so `plainDateISO(timeZoneId())` round-trips.
    time_now_plain_in_host_zone(input: u32, length: u32, date_only: u32, output: u32) => store(
        [(input, length)], output, |[zone]| {
            // `None` is the host's own zone, whose offset depends on the sampled instant.
            let fixed = match crate::parse::fixed_zone_offset(zone) {
                Err(Error::Syntax)
                    if HostZoneId::get().is_some_and(|id| id.bytes().eq_ignore_ascii_case(zone)) =>
                {
                    None
                }
                offset => Some(offset?),
            };
            let now = SystemInstant::now();
            let offset = match fixed {
                Some(offset) => offset,
                None => now.host_offset()?,
            };
            now.plain(offset, date_only != 0)
        },
    );
    time_date_parse(input: u32, length: u32, output: u32) => scalar(
        [(input, length)],
        output,
        |[input]| match crate::parse_date_milliseconds(input) {
            Ok(value) => Ok(value),
            Err(Error::UnsupportedDateFormat) => Err(Error::UnsupportedDateFormat),
            Err(_) => Ok(f64::NAN),
        },
    );
    time_date_iso(value: f64, output: u32, capacity: u32) => transform([], output, capacity, |[], output| {
        Instant::from_epoch_milliseconds(value)?.format_milliseconds(output)
    });
    time_date_text(
        value: f64,
        form: u32,
        names: u32,
        names_length: u32,
        zone: u32,
        zone_length: u32,
        output: u32,
        capacity: u32,
    ) => transform(
        [(names, names_length), (zone, zone_length)],
        output,
        capacity,
        |texts, output| crate::date_text(value, form, texts, output),
    );
    time_instant_parse(input: u32, length: u32, output: u32) => store(
        [(input, length)],
        output,
        |[input]| Instant::parse(input),
    );
    time_instant_from_ms(value: f64, output: u32) => store(
        [],
        output,
        |[]| Instant::from_epoch_milliseconds(value),
    );
    time_instant_ms(input: u32, output: u32) => scalar([(input, 16)], output, |[input]| {
        Ok(instant(input)?.epoch_milliseconds() as f64)
    });
    time_instant_format(input: u32, output: u32, capacity: u32) => transform(
        [(input, 16)],
        output,
        capacity,
        |[input], output| instant(input)?.format(output),
    );
    time_plain_parse(input: u32, length: u32, output: u32) => store(
        [(input, length)],
        output,
        |[input]| PlainDateTime::parse(input),
    );
    time_plain_date_parse(input: u32, length: u32, output: u32) => store(
        [(input, length)],
        output,
        |[input]| PlainDateTime::parse_plain_date(input),
    );
    time_plain_date_from_fields(year: f64, month: f64, day: f64, overflow: u32, output: u32) => store(
        [],
        output,
        |[]| PlainDateTime::from_fields(year, month, day, constrain(overflow)?),
    );
    time_plain_date_time_from_fields(
        year: f64,
        month: f64,
        day: f64,
        hour: f64,
        minute: f64,
        second: f64,
        millisecond: f64,
        microsecond: f64,
        nanosecond: f64,
        overflow: u32,
        output: u32,
    ) => store([], output, |[]| {
        PlainDateTime::from_date_time_fields(
            [
                year,
                month,
                day,
                hour,
                minute,
                second,
                millisecond,
                microsecond,
                nanosecond,
            ],
            constrain(overflow)?,
        )
    });
    time_plain_add_days(input: u32, days: f64, output: u32) => store(
        [(input, 16)],
        output,
        |[input]| plain(input)?.add_days(count(days)?),
    );
    time_plain_add_calendar(
        input: u32,
        years: f64,
        months: f64,
        weeks: f64,
        days: f64,
        overflow: u32,
        output: u32,
    ) => store([(input, 16)], output, |[input]| {
        let constrain = constrain(overflow)?;
        let [y, m, w, d] = [years, months, weeks, days].map(count);
        let fields = [y?, m?, w?, d?];
        // Temporal rejects durations whose nonzero fields disagree in sign.
        let mut signs = fields.iter().map(|n| n.signum()).filter(|&s| s != 0);
        if let Some(first) = signs.next()
            && signs.any(|s| s != first)
        {
            return Err(Error::Range);
        }
        let [y, m, w, d] = fields;
        plain(input)?.add_calendar(y, m, w, d, constrain)
    });
    time_plain_until_part(a: u32, b: u32, largest_unit: u32, part: u32, output: u32) => scalar(
        [(a, 16), (b, 16)],
        output,
        |[a, b]| {
            let unit = code::<Unit>(largest_unit)?;
            let part = code::<DurationPart>(part)?;
            let (a, b) = (plain(a)?, plain(b)?);
            let (years, months, weeks, days) = match unit {
                Unit::Year | Unit::Month => {
                    let (months, days) = a.until_months_and_days(b);
                    if unit == Unit::Year {
                        (months / 12, months % 12, 0, days)
                    } else {
                        (0, months, 0, days)
                    }
                }
                Unit::Day | Unit::Week => {
                    let days = b.day_and_nanosecond().0 - a.day_and_nanosecond().0;
                    if unit == Unit::Week {
                        (0, 0, days / 7, days % 7)
                    } else {
                        (0, 0, 0, days)
                    }
                }
            };
            Ok(f64::from(match part {
                DurationPart::Years => years,
                DurationPart::Months => months,
                DurationPart::Weeks => weeks,
                DurationPart::Days => days,
            }))
        },
    );
    time_plain_part(input: u32, part: u32, output: u32) => scalar(
        [(input, 16)],
        output,
        |[input]| {
            let part = code::<DatePart>(part)?;
            let value = plain(input)?;
            let (year, month, day) = value.date();
            let (hour, minute, second, fraction) = value.time();
            Ok(match part {
                DatePart::Year => f64::from(year),
                DatePart::Month => f64::from(month),
                DatePart::Day => f64::from(day),
                DatePart::Hour => f64::from(hour),
                DatePart::Minute => f64::from(minute),
                DatePart::Second => f64::from(second),
                DatePart::Millisecond => f64::from(fraction / 1_000_000),
                DatePart::Microsecond => f64::from(fraction / 1_000 % 1_000),
                DatePart::Nanosecond => f64::from(fraction % 1_000),
                DatePart::Weekday => f64::from(value.weekday()),
            })
        },
    );
    time_plain_format(input: u32, output: u32, capacity: u32) => transform(
        [(input, 16)],
        output,
        capacity,
        |[input], output| plain(input)?.format(output),
    );
    time_plain_date_format(input: u32, output: u32, capacity: u32) => transform(
        [(input, 16)],
        output,
        capacity,
        |[input], output| plain(input)?.format_plain_date(output),
    );
}

/// Read a UTC date field, returning `NaN` for invalid time values.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn time_date_part(ms: f64, part: u32) -> f64 {
    crate::date_part(ms, part)
}

/// UTC construction with overflowing calendar fields.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn time_date_utc(
    year: f64,
    month: f64,
    day: f64,
    hour: f64,
    minute: f64,
    second: f64,
    ms: f64,
) -> f64 {
    crate::date_utc([year, month, day, hour, minute, second, ms])
}

/// Compute an updated UTC timestamp for a `Date` setter call. Compiled code owns and updates the `Date` object.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn time_date_set(
    time: f64,
    part: u32,
    count: u32,
    a: f64,
    b: f64,
    c: f64,
    d: f64,
) -> f64 {
    crate::date_set(time, part, count as usize, [a, b, c, d])
}

unsafe fn transform<const N: usize>(
    inputs: [(u32, u32); N],
    output: u32,
    capacity: u32,
    operation: impl FnOnce([&[u8]; N], &mut [u8]) -> Result<usize, Error>,
) -> u64 {
    let Some(output) = GuestRange::new(output, capacity) else {
        return 6 << 32;
    };
    let mut borrowed = [&[][..]; N];
    for (bytes, (pointer, length)) in borrowed.iter_mut().zip(inputs) {
        let Some(input) = GuestRange::new(pointer, length) else {
            return 6 << 32;
        };
        if input.overlaps(output) {
            return 6 << 32;
        }
        *bytes = unsafe { input.bytes() };
    }
    // SAFETY: ranges are in bounds and disjoint; the caller supplies initialization
    // and exclusive output ownership outside the library's own stack/data.
    let result = operation(borrowed, unsafe { output.bytes_mut() });
    match result {
        Ok(length) => length as u64,
        Err(error) => {
            (match error {
                Error::Syntax => 1,
                Error::Range => 2,
                Error::UnsupportedAnnotation => 3,
                Error::Capacity => 4,
                Error::UnsupportedDateFormat => 5,
            }) << 32
        }
    }
}

/// Writes an eight-byte f64 result through `transform`.
unsafe fn scalar<const N: usize>(
    inputs: [(u32, u32); N],
    output: u32,
    operation: impl FnOnce([&[u8]; N]) -> Result<f64, Error>,
) -> u64 {
    unsafe {
        transform(inputs, output, 8, |inputs, output| {
            output.copy_from_slice(&operation(inputs)?.to_le_bytes());
            Ok(8)
        })
    }
}

/// Writes a 16-byte stored value through `transform`.
unsafe fn store<const N: usize, T: Stored>(
    inputs: [(u32, u32); N],
    output: u32,
    operation: impl FnOnce([&[u8]; N]) -> Result<T, Error>,
) -> u64 {
    unsafe {
        transform(inputs, output, 16, |inputs, output| {
            operation(inputs)?.write(output);
            Ok(16)
        })
    }
}

/// A value with the module's 16-byte storage layout.
trait Stored {
    fn write(self, output: &mut [u8]);
}

impl Stored for Instant {
    fn write(self, output: &mut [u8]) {
        output.copy_from_slice(&self.epoch_nanoseconds().to_le_bytes());
    }
}

impl Stored for PlainDateTime {
    fn write(self, output: &mut [u8]) {
        let (day, nanosecond) = self.day_and_nanosecond();
        output[..4].copy_from_slice(&day.to_le_bytes());
        output[4..8].fill(0);
        output[8..].copy_from_slice(&nanosecond.to_le_bytes());
    }
}

fn instant(input: &[u8]) -> Result<Instant, Error> {
    let bytes = input.try_into().map_err(|_| Error::Capacity)?;
    Instant::from_epoch_nanoseconds(i128::from_le_bytes(bytes))
}

fn plain(input: &[u8]) -> Result<PlainDateTime, Error> {
    let day = i32::from_le_bytes(input[..4].try_into().map_err(|_| Error::Capacity)?);
    let nanosecond = u64::from_le_bytes(input[8..].try_into().map_err(|_| Error::Capacity)?);
    PlainDateTime::from_day_and_nanosecond(day, nanosecond)
}

/// Decode a shared ABI code, mapping unknown values to range errors.
fn code<T: TryFrom<u32>>(value: u32) -> Result<T, Error> {
    T::try_from(value).map_err(|_| Error::Range)
}

/// Whether the overflow code selects Temporal's `constrain` mode.
fn constrain(overflow: u32) -> Result<bool, Error> {
    Ok(code::<Overflow>(overflow)? == Overflow::Constrain)
}

/// An integral duration field, bounded so day arithmetic cannot overflow i64.
fn count(value: f64) -> Result<i64, Error> {
    if !value.is_finite() || value.abs() > 200_000_002.0 || value != (value as i64) as f64 {
        return Err(Error::Range);
    }
    Ok(value as i64)
}
