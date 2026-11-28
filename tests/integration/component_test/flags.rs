//! WIT flags cross the boundary as one canonical word in every position.
use super::*;
use wasmtime::component::{Resource, ResourceType};

#[test]
fn imported_resource_method_receives_selected_flags() -> Result<()> {
    boundary!(
        "package sample:settings;
         interface controls {
             flags modes { quiet, buffered, read-only }
             resource channel { constructor(); configure: func(options: modes); }
         }
         world boundary { import controls; export run: func(); }"
    );
    use sample::settings::controls::Modes;
    struct Channel;
    let source = "import { Channel } from 'sample:settings/controls';
        export function run() { new Channel().configure({ quiet: true, readOnly: true }); }";
    let engine = Engine::default();
    let component = Component::new(
        &engine,
        Standard.component(WIT, "boundary", "controls.ts", source)?,
    )?;
    let mut linker = Linker::<Option<Modes>>::new(&engine);
    let mut controls = linker.instance("sample:settings/controls")?;
    controls.resource("channel", ResourceType::host::<Channel>(), |_, _| Ok(()))?;
    controls.func_wrap("[constructor]channel", |_, ()| {
        Ok((Resource::<Channel>::new_own(0),))
    })?;
    controls.func_wrap(
        "[method]channel.configure",
        |mut store, (_, modes): (Resource<Channel>, Modes)| {
            assert!(store.data_mut().replace(modes).is_none());
            Ok(())
        },
    )?;
    let mut store = Store::new(&engine, None);
    let instance = linker.instantiate(&mut store, &component)?;
    instance
        .get_typed_func::<(), ()>(&mut store, "run")?
        .call(&mut store, ())?;
    assert_eq!(store.data(), &Some(Modes::QUIET | Modes::READ_ONLY));
    Ok(())
}

#[test]
fn imported_functions_lower_flags_arguments_and_lift_flags_results() -> Result<()> {
    boundary!(
        "package sample:settings;
         interface controls {
             flags modes { quiet, buffered, read-only }
             apply: func(options: modes);
             current: func() -> modes;
             resource channel {
                 constructor(options: modes);
                 open: static func(options: modes) -> channel;
                 modes: func() -> modes;
             }
         }
         world boundary { import controls; export run: func() -> u32; }"
    );
    use sample::settings::controls::Modes;
    struct Channel;
    let source = "import { apply, current, Channel } from 'sample:settings/controls';
        import type { Modes } from 'sample:settings/controls';
        function bits(modes: Modes) {
            return (modes.quiet ? 1 : 0) + (modes.buffered ? 2 : 0) + (modes.readOnly ? 4 : 0);
        }
        export function run() {
            apply({ quiet: false, buffered: undefined, readOnly: true });
            const now = current();
            apply(now);
            const channel = new Channel({ quiet: now.quiet, readOnly: now.readOnly });
            const opened = Channel.open({ buffered: !now.buffered });
            return bits(now) * 100 + bits(channel.modes()) * 10 + bits(opened.modes());
        }";
    let engine = Engine::default();
    let component = Component::new(
        &engine,
        Standard.component(WIT, "boundary", "controls.ts", source)?,
    )?;
    let mut linker = Linker::<Vec<Modes>>::new(&engine);
    let mut controls = linker.instance("sample:settings/controls")?;
    controls.resource("channel", ResourceType::host::<Channel>(), |_, _| Ok(()))?;
    controls.func_wrap("apply", |mut store, (modes,): (Modes,)| {
        store.data_mut().push(modes);
        Ok(())
    })?;
    controls.func_wrap("current", |_, ()| Ok((Modes::QUIET | Modes::READ_ONLY,)))?;
    controls.func_wrap("[constructor]channel", |mut store, (modes,): (Modes,)| {
        store.data_mut().push(modes);
        Ok((Resource::<Channel>::new_own(0),))
    })?;
    controls.func_wrap("[static]channel.open", |mut store, (modes,): (Modes,)| {
        store.data_mut().push(modes);
        Ok((Resource::<Channel>::new_own(1),))
    })?;
    controls.func_wrap(
        "[method]channel.modes",
        |_, (channel,): (Resource<Channel>,)| {
            Ok((match channel.rep() {
                0 => Modes::BUFFERED,
                _ => Modes::QUIET | Modes::BUFFERED | Modes::READ_ONLY,
            },))
        },
    )?;
    let mut store = Store::new(&engine, Vec::new());
    let instance = linker.instantiate(&mut store, &component)?;
    let (bits,) = instance
        .get_typed_func::<(), (u32,)>(&mut store, "run")?
        .call(&mut store, ())?;
    assert_eq!(bits, 527);
    assert_eq!(
        store.data(),
        &[
            Modes::READ_ONLY,
            Modes::QUIET | Modes::READ_ONLY,
            Modes::QUIET | Modes::READ_ONLY,
            Modes::BUFFERED,
        ]
    );
    Ok(())
}

#[test]
fn exported_functions_lift_flags_arguments_and_lower_flags_results() -> Result<()> {
    boundary!(
        "package test:switches;
         world boundary {
             flags modes { quiet, buffered, read-only }
             flags wide { a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q }
             record holder { modes: modes, label: string }
             export toggle: func(options: modes) -> modes;
             export rotate: func(options: wide) -> wide;
             export each: func(all: list<modes>) -> list<modes>;
             export nested: func(value: holder) -> option<modes>;
         }"
    );
    let mut component = Instance::compile(
        WIT,
        "import type { Holder, Modes, Wide } from './types/world';
        export function toggle(options: Modes): Modes {
            return { quiet: !options.quiet, buffered: options.buffered, readOnly: !options.readOnly };
        }
        export function rotate(options: Wide) { return { a: options.q, q: options.a, i: true }; }
        export function each(all: Modes[]) { return all.map(modes => toggle(modes)); }
        export function nested(value: Holder) { return value.label.length > 0 ? value.modes : null; }",
    )?;
    for (input, expected) in [
        (Modes::QUIET, Modes::READ_ONLY),
        (
            Modes::BUFFERED,
            Modes::QUIET | Modes::BUFFERED | Modes::READ_ONLY,
        ),
        (Modes::QUIET | Modes::READ_ONLY, Modes::empty()),
    ] {
        component.check("toggle", (input,), &expected)?;
    }
    component.check("rotate", (Wide::A | Wide::H,), &(Wide::Q | Wide::I))?;
    component.check("rotate", (Wide::Q,), &(Wide::A | Wide::I))?;
    component.check(
        "each",
        (vec![Modes::QUIET, Modes::empty(), Modes::BUFFERED],),
        &vec![
            Modes::READ_ONLY,
            Modes::QUIET | Modes::READ_ONLY,
            Modes::QUIET | Modes::BUFFERED | Modes::READ_ONLY,
        ],
    )?;
    for (label, modes, expected) in [
        (
            "on",
            Modes::QUIET | Modes::BUFFERED,
            Some(Modes::QUIET | Modes::BUFFERED),
        ),
        ("", Modes::READ_ONLY, None),
    ] {
        let label = label.to_owned();
        component.check("nested", (Holder { modes, label },), &expected)?;
    }
    Ok(())
}
