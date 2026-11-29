use super::{Component, Engine, Linker, Result, Standard, Store};
use wasmtime_wasi::p3::bindings::clocks::system_clock::Instant;

#[derive(Default)]
struct Clock {
    seconds: i64,
    nanoseconds: u32,
    offset: Option<i64>,
    reads: u32,
    lookups: u32,
}

#[test]
fn temporal_now_defaults_to_utc_in_a_system_clock_only_world() -> Result<()> {
    let bytes = Standard.component(
        "package test:time; world app { import wasi:clocks/system-clock@0.3.0; export run: func() -> string; }",
        "app", "utc.ts",
        "export function run() {
            const zone = undefined;
            return Temporal.Now.plainDateISO(zone).toString() + ' ' + Temporal.Now.timeZoneId();
        }",
    )?;
    let engine = Engine::default();
    let component = Component::new(&engine, bytes)?;
    let mut linker = Linker::new(&engine);
    linker
        .instance("wasi:clocks/system-clock@0.3.0")?
        .func_wrap("now", |_, ()| {
            Ok((Instant {
                seconds: -1,
                nanoseconds: 999_999_999,
            },))
        })?;
    let mut store = Store::new(&engine, ());
    let instance = linker.instantiate(&mut store, &component)?;
    let run = instance.get_typed_func::<(), (String,)>(&mut store, "run")?;
    assert_eq!(run.call(&mut store, ())?.0, "1969-12-31 UTC");
    Ok(())
}

#[test]
fn temporal_now_uses_the_offset_at_the_sampled_instant() -> Result<()> {
    let bytes = Standard.component(
        "package test:time; world app {
            include wasi:clocks/imports@0.3.0;
            export local-date: func() -> string;
            export local-time: func(zone: option<string>) -> string;
            export instant: func() -> string;
            export zone-id: func() -> string;
        }",
        "app",
        "now.ts",
        "export function localDate() { return Temporal.Now.plainDateISO().toString(); }
         export function localTime(zone: string | null) {
             try { return Temporal.Now.plainDateTimeISO(zone ?? undefined).toString(); }
             catch (e) { return e.name; }
         }
         export function instant() { return Temporal.Now.instant().toString(); }
         export function zoneId() { return Temporal.Now.timeZoneId(); }",
    )?;
    let engine = Engine::default();
    let component = Component::new(&engine, bytes)?;
    let mut linker = Linker::<Clock>::new(&engine);
    linker
        .instance("wasi:clocks/system-clock@0.3.0")?
        .func_wrap("now", |mut store, ()| {
            let clock = store.data_mut();
            clock.reads += 1;
            Ok((Instant {
                seconds: clock.seconds,
                nanoseconds: clock.nanoseconds,
            },))
        })?;
    let mut timezone = linker.instance("wasi:clocks/timezone@0.3.0")?;
    timezone.func_wrap("utc-offset", |mut store, (at,): (Instant,)| {
        let clock = store.data_mut();
        assert_eq!(
            (at.seconds, at.nanoseconds),
            (clock.seconds, clock.nanoseconds)
        );
        clock.lookups += 1;
        Ok((clock.offset,))
    })?;
    timezone.func_wrap("iana-id", |store, ()| {
        Ok((store.data().offset.map(|_| "America/New_York".to_owned()),))
    })?;
    let mut store = Store::new(&engine, Clock::default());
    let instance = linker.instantiate(&mut store, &component)?;
    let date = instance.get_typed_func::<(), (String,)>(&mut store, "local-date")?;
    let time = instance.get_typed_func::<(Option<&str>,), (String,)>(&mut store, "local-time")?;
    let instant = instance.get_typed_func::<(), (String,)>(&mut store, "instant")?;
    let zone = instance.get_typed_func::<(), (String,)>(&mut store, "zone-id")?;
    for (seconds, nanos, offset, local) in [
        (
            1_768_451_400,
            123_456_789,
            Some(-18_000_000_000_000),
            "2026-01-14T23:30:00.123456789",
        ),
        (
            1_784_089_800,
            0,
            Some(-14_400_000_000_000),
            "2026-07-15T00:30:00",
        ),
        (0, 1, Some(-2), "1969-12-31T23:59:59.999999999"),
        (-1, 999_999_999, None, "1969-12-31T23:59:59.999999999"),
    ] {
        *store.data_mut() = Clock {
            seconds,
            nanoseconds: nanos,
            offset,
            ..Clock::default()
        };
        assert_eq!(date.call(&mut store, ())?.0, &local[..10]);
        assert_eq!(time.call(&mut store, (None,))?.0, local);
        let expected_id = if offset.is_some() {
            "America/New_York"
        } else {
            "UTC"
        };
        assert_eq!(zone.call(&mut store, ())?.0, expected_id);
        assert_eq!((store.data().reads, store.data().lookups), (2, 2));
    }
    assert_eq!(
        instant.call(&mut store, ())?.0,
        "1969-12-31T23:59:59.999999999Z"
    );
    assert_eq!(
        time.call(&mut store, (Some("+05:30"),))?.0,
        "1970-01-01T05:29:59.999999999"
    );
    for invalid in ["Europe/Vienna", "+24:00", "+00:00:30", ""] {
        assert_eq!(time.call(&mut store, (Some(invalid),))?.0, "RangeError");
    }
    assert_eq!((store.data().reads, store.data().lookups), (4, 2));
    Ok(())
}
