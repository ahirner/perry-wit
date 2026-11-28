//! An exported function stays a component export when the guest also uses it as a value.
use super::*;

#[test]
fn exported_function_passed_as_a_callback_stays_exported() -> Result<()> {
    let wit = "package test:callback; world api { export flip: func(x: s32) -> s32; export run: func() -> s32; }";
    let source = "export function flip(x: number): number { return -x; }
        export function run(): number { return [1, 2, 3].map(flip).reduce((a, b) => a + b, 0); }";
    let component = Component::new(
        &Engine::default(),
        Standard.component(wit, "api", "callback.ts", source)?,
    )?;
    let mut store = Store::new(component.engine(), ());
    let instance = Linker::new(component.engine()).instantiate(&mut store, &component)?;
    let run = instance.get_typed_func::<(), (i32,)>(&mut store, "run")?;
    assert_eq!(run.call(&mut store, ())?, (-6,));
    let flip = instance.get_typed_func::<(i32,), (i32,)>(&mut store, "flip")?;
    assert_eq!(flip.call(&mut store, (5,))?, (-5,));
    Ok(())
}
