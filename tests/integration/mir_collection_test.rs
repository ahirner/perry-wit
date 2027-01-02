//! Collector behaviour of compiled core modules: reclamation, forced collection with
//! poisoning, retained roots across suspension, and allocation and root-slot counts.
use crate::core_program::{Counter, Program};

mod arrays;

#[test]
fn weak_ref_targets_survive_the_checkpoint_then_clear_without_a_strong_owner() {
    let mut program = Program::checked(
        r#"
interface Cell { id: number }
const owners: Cell[] = [{ id: 41 }];
const retained = new WeakRef(owners[0]);
const transient = new WeakRef({ id: 1 });
function read(ref: WeakRef<Cell>): number { return ref.deref()?.id ?? 0; }
export async function run(step: number): Promise<number> {
    if (step === 1) {
        if (retained.deref() !== owners[0] || transient.deref() !== undefined) return -1;
        owners.length = 0;
    }
    await 0;
    return read(retained) + read(transient);
}
"#,
        "weak-ref.ts",
    );
    program.stress_collection(true);
    assert_eq!(program.throwing("run", 0.0), (42.0, 0));
    assert_eq!(program.throwing("run", 1.0), (41.0, 0));
    assert_eq!(program.throwing("run", 2.0), (0.0, 0));
}

#[test]
fn finalization_keeps_holdings_and_runs_once_after_the_last_strong_owner_disappears() {
    let mut program = Program::checked(
        r#"
const owners = [{ id: 1 }];
const reference = new WeakRef(owners[0]);
let total = 0;
const registry = new FinalizationRegistry<{ amount: number }>(function(this: unknown, held) {
    if (this !== undefined || arguments.length !== 1) throw new Error("wrong callback arguments");
    if (reference.deref() !== undefined) throw new Error("target still live");
    total += held.amount;
    queueMicrotask(() => { total++; });
});
export async function run(step: number): Promise<number> {
    if (step === 0) {
        const discarded = new FinalizationRegistry<number>(n => { total += n; });
        discarded.register(owners[0], 100);
        registry.register(owners[0], { amount: 41 }, discarded);
    }
    if (step === 1) owners.length = 0;
    await 0;
    return total;
}
"#,
        "finalization.ts",
    );
    program.stress_collection(true);
    for (step, expected) in [0.0, 0.0, 42.0, 42.0].into_iter().enumerate() {
        assert_eq!(
            program.throwing("run", step as f64),
            (expected, 0),
            "step {step}"
        );
    }
}

#[test]
fn finalization_can_cancel_pending_cells_and_defer_new_registrations_during_cleanup() {
    let mut program = Program::checked(
        r#"
const token = Symbol("shared");
let calls = 0;
const registry = new FinalizationRegistry<number>(amount => {
    calls += registry.unregister(token) ? amount : 100;
    throw new Error("cleanup");
});
const other = new FinalizationRegistry<number>(amount => {
    calls += amount;
    if (amount === 2) {
        const next = {};
        other.register(next, 1, next);
    }
});
export function run(step: number): number {
    if (step === 0) {
        const target = {};
        registry.register(target, 40, token);
        registry.register(target, 40, token);
        other.register(target, 2, token);
    }
    return calls;
}
"#,
        "unregister.ts",
    );
    program.stress_collection(true);
    assert_eq!(program.throwing("run", 0.0), (0.0, 0));
    assert_eq!(program.throwing("run", 1.0), (42.0, 0));
    assert_eq!(program.throwing("run", 2.0), (43.0, 0));
    assert_eq!(program.throwing("run", 3.0), (43.0, 0));

    let mut program = Program::checked(
        r#"
const registry = new FinalizationRegistry<number>(() => { process.exit(0); });
export function run(step: number): number {
    if (step === 0) registry.register({}, step);
    return step;
}
export async function later(step: number) {
    queueMicrotask(() => { process.exit(0); });
    return step;
}
"#,
        "exit.ts",
    );
    program.stress_collection(true);
    assert!((0..2).any(|step| program.throwing("run", f64::from(step)).1 == 5));
    assert_eq!(program.throwing("later", 0.0).1, 5);

    for source in [
        "process.exit(1); export async function run(x: number): Promise<number> { return x; }",
        "process.exit(1); export function run(x: number): number { if (x < 0) throw new Error(); return x; }",
        "let ran = 0; queueMicrotask(() => { ran = 1; }); process.exit(1); export function run(x: number): number { if (x < 0) throw new Error(); return ran + x; }",
    ] {
        let mut program = Program::new(source);
        assert_eq!(program.throwing("run", 7.0), (0.0, 5), "{source}");
        assert_eq!(program.throwing("run", 7.0), (0.0, 5), "repeat {source}");
    }
    for source in [
        "throw new Error('init'); export async function run(x: number): Promise<number> { return x; }",
        "throw new Error('init'); export function run(x: number): number { if (x < 0) throw new Error(); return x; }",
        "const fail = true; if (fail) throw new Error('init'); else process.exit(1); export async function run(x: number): Promise<number> { return x; }",
        "process.exit(1); export function run(x: number): number { return x; }",
    ] {
        let mut program = Program::new(source);
        let run = program
            .instance
            .get_func(&mut program.store, "run")
            .unwrap();
        let mut out = vec![wasmtime::Val::I32(0); run.ty(&program.store).results().len()];
        let call = run.call(
            &mut program.store,
            &[wasmtime::Val::F64(7.0_f64.to_bits())],
            &mut out,
        );
        assert!(call.is_err(), "{source}");
    }
}

#[test]
fn missing_destructured_fields_apply_defaults_on_closed_records() {
    let mut program = Program::new(
        "export function run(n: number) { const item = {n}; const {a = 3} = item; const {b = 5, ...rest} = item; return a + b + rest.n; }",
    );
    assert_eq!(program.number("run", 4.0), 12.0);
}

#[test]
fn unchanged_module_graph_does_not_collect_on_every_export() {
    let source = r#"
interface Cell { value: number; next: Cell | null }
function build() {
  let head: Cell = { value: 0, next: null };
  for (let i = 1; i < 5000; i++) head = { value: i, next: head };
  return head;
}
const saved: Cell = build();
export function run(n: number) { return saved.value + n; }
"#;
    let mut program = Program::checked(source, "retained.ts");
    assert_eq!(program.number("run", 1.0), 5000.0);
    let before = program.counter(Counter::Collections);
    for i in 0..100 {
        assert_eq!(program.number("run", f64::from(i)), 4999.0 + f64::from(i));
    }
    assert_eq!(program.counter(Counter::Collections), before);
}

#[test]
fn collection_reclaims_overwrites_and_preserves_reachable_cycles() {
    let mut program = Program::new(
        r#"
interface Node { value: number; next: Node | null }
export function run(n: number): number {
  const first: Node = { value: 7, next: null };
  const second: Node = { value: 11, next: first };
  first.next = second;
  const latest: Node[] = [first];
  for (let i = 0; i < n; i++) latest[0] = { value: i, next: null };
  const next = first.next;
  if (next === null) return -1;
  if (next.next !== first) return -2;
  return first.value + next.value + latest[0].value;
}
"#,
    );
    assert_eq!(program.throwing("run", 200_000.0), (200_017.0, 0));
    assert!(
        program.memory_bytes() <= 512 * 1024,
        "{} bytes",
        program.memory_bytes()
    );
}

#[test]
fn completed_async_frames_and_promises_are_collectible() {
    let mut program = Program::new(
        r#"
interface Cell { value: number; next: Cell | null }
async function advance(cell: Cell): Promise<Cell> {
  const pending = Promise.resolve(cell);
  const first = await pending;
  const again = await pending;
  return { value: first.value + again.value, next: null };
}
export async function run(n: number) {
  let current: Cell = { value: 1, next: null };
  for (let i = 0; i < n; i++) {
    const cell: Cell = { value: i, next: current };
    current = await advance(cell);
  }
  return current.value;
}
"#,
    );
    assert_eq!(program.throwing("run", 200_000.0), (399_998.0, 0));
    assert!(
        program.memory_bytes() <= 512 * 1024,
        "completed async objects accumulated: {} bytes",
        program.memory_bytes()
    );
}

#[test]
fn builtin_churn_preserves_shared_views_and_reclaims_temporaries() {
    let mut program = Program::new(
        r#"
export function run(n: number): number {
  const initial = new TextEncoder().encode('é🙂!');
  const retained = initial.subarray(2, 6);
  const prefix = ('prefix-' + n).slice(0, 6);
  const parsed = JSON.parse('{"keep":{"value":17},"drop":[1,2,3]}').keep;
  let total = 0;
  for (let i = 0; i < n; i++) {
    const bytes = new Uint8Array([i, 7, 8]);
    const tail = bytes.subarray(1);
    tail[0] = 9;
    const text = ('é🙂-' + i).slice(1, 3);
    total = (total + text.length + bytes[1]) % 100003;
    const json = JSON.parse('{"value":5}');
    total = (total + json.value) % 100003;
  }
  return total + retained.length + prefix.length + parsed.value;
}
"#,
    );
    assert_eq!(
        program.throwing("run", 200_000.0),
        ((200_000.0 * 16.0) % 100003.0 + 27.0, 0)
    );
    let warmed = program.memory_bytes();
    assert!(
        warmed <= 1024 * 1024,
        "builtin churn retained {warmed} bytes"
    );
    program.throwing("run", 400_000.0);
    assert_eq!(
        program.memory_bytes(),
        warmed,
        "builtin memory did not stabilize"
    );
}

#[test]
fn forced_collection_poisoning_preserves_suspended_and_persistent_roots() {
    let source = r#"
interface Cell { value: number; next: Cell | null }
let saved: Cell = { value: 7, next: null };
saved.next = saved;
async function compute(n: number): Promise<number> {
    const bytes = new TextEncoder().encode('é🙂');
    const alias = bytes.subarray(2);
    const payload = JSON.parse('{"value":11}');
    const cell: Cell = { value: n, next: saved };
    const settled = await Promise.all([Promise.resolve(n), Promise.resolve(n + 1)]);
    for (let i = 0; i < n; i++) {
        const temporary: Cell = { value: i, next: null };
        saved.value = temporary.value;
        const text = 'iteration:' + i;
        if (text.length < 2) throw new Error('bad text');
    }
    if (cell.next === null) throw new Error('missing cell');
    return cell.value + cell.next.value + alias[0] + payload.value + settled[1];
}
export async function run(n: number) { return await compute(n); }
"#;
    let mut program = Program::checked(source, "stress.ts");
    program.stress_collection(true);
    for n in [40.0, 80.0, 120.0] {
        assert_eq!(program.throwing("run", n), (3.0 * n + 251.0, 0));
        for counter in [Counter::Pins, Counter::Roots] {
            assert_eq!(
                program.counter(counter),
                0,
                "completed task retained {counter:?}"
            );
        }
    }
    assert!(
        program.counter(Counter::Collections) > 240,
        "safe points did not force collection"
    );
    assert!(
        program.counter(Counter::LiveBytes) < 128,
        "only module state should survive"
    );
}

#[test]
fn private_capture_cells_share_storage_and_shared_cells_keep_their_identity() {
    let mut program = Program::checked(
        r#"
function counter(start: number) {
  let value = start, sum = start * 2;
  return (n: number) => { value += n; sum += value; return sum; };
}
function pair(start: number) {
  let current = { value: start };
  const write = (value: number) => { current = { value }; };
  return { write, read: () => current.value };
}
export function privateCells(count: number) {
  let add = counter(0), sum = 0;
  for (let i = 0; i < count; i++) {
    if (i > 0) add = counter(i);
    sum += add(1) + add(2);
  }
  return sum;
}
export function shared(start: number) {
  const pairs = [pair(start), pair(start)];
  pairs[0].write(start + 1);
  pairs[1].write(start + 2);
  return 10 * pairs[0].read() + pairs[1].read();
}
"#,
        "captures.ts",
    );
    program.stress_collection(true);
    assert_eq!(program.number("shared", 5.0), 67.0);
    let before = program.counter(Counter::Allocations);
    assert_eq!(program.number("privateCells", 8.0), 236.0);
    let allocated = program.counter(Counter::Allocations) - before;
    assert!(
        allocated <= 16,
        "allocated {allocated} objects for eight closures"
    );
}

#[test]
fn proven_frame_records_reuse_storage_across_calls_and_iterations() {
    let source = r#"
interface Cell { value: number }
function fail(): never { throw new RangeError('negative'); }
export function inspect(cell: Cell) {
    if (cell.value < 0) fail();
    let result = 0;
    for (let i = 0; i < 3; i++) result = result + cell.value++;
    return result;
}
export function run(n: number) {
    let result = 0;
    for (let i = 0; i < n; i++) {
        const cell: Cell = { value: i };
        result = result + inspect(cell);
    }
    return result;
}
"#;
    let mut program = Program::checked(source, "frames.ts");
    program.stress_collection(true);
    assert_eq!(program.number("run", 40.0), 2460.0);
    program.stress_collection(false);
    assert_eq!(
        program.number("run", 200_000.0),
        3.0 * 200_000.0 * 200_001.0 / 2.0
    );
    assert_eq!(
        program.counter(Counter::Allocations),
        2,
        "one frame per activation, independent of iterations"
    );
    assert_eq!(program.counter(Counter::LiveBytes), 0);
    assert!(program.memory_bytes() <= 512 * 1024);
}

#[test]
fn mutable_dates_survive_calls_suspension_and_collection() {
    let source = r#"
let saved: Date = new Date(0);
function set(date: Date, time: number) { return date.setTime(time); }
export async function run(n: number): Promise<number> {
    const alias = saved;
    const dates: Date[] = [saved];
    for (let i = 0; i < n; i++) {
        const temporary = new Date(i);
        set(temporary, i + 1);
        saved = temporary;
    }
    const result = await Promise.resolve(saved.getTime());
    set(alias, 7);
    return result + dates[0].getTime();
}
"#;
    let mut program = Program::checked(source, "dates.ts");
    let initial = program.memory_bytes();
    program.stress_collection(true);
    assert_eq!(program.throwing("run", 120.0), (127.0, 0));
    program.stress_collection(false);
    assert_eq!(program.throwing("run", 200_000.0), (200_007.0, 0));
    let size = program.memory_bytes();
    let live = program.counter(Counter::LiveBytes);
    assert!(
        size <= 512 * 1024,
        "initial={initial} size={size} live={live:?}"
    );
}

#[test]
fn temporal_values_survive_collection_and_reclaim_temporary_storage() {
    let source = r#"
interface CalendarValues { date: Temporal.PlainDate; time: Temporal.PlainDateTime; }
let saved: Temporal.Instant = Temporal.Instant.fromEpochMilliseconds(-1);
export async function run(n: number): Promise<number> {
    const original = saved;
    const values: CalendarValues = { date: Temporal.PlainDate.from('2024-02-28'),
        time: Temporal.PlainDateTime.from({year:2024, month:2, day:28, hour:12, minute:30, millisecond:123, microsecond:456, nanosecond:789}, {overflow:'reject'}) };
    const dates: Temporal.PlainDate[] = [values.date];
    for (let i = 0; i < n; i++) {
        saved = Temporal.Instant.fromEpochMilliseconds(i);
        const next = values.date.add({ days: 1 });
        if (next.day !== 29 || next.toString() !== '2024-02-29') throw 1;
        if (saved.toString().length === 0) throw 2;
    }
    const settled = await Promise.resolve(saved);
    if (original.toString().length === 0 || dates[0].day !== 28) throw 3;
    if (values.time.nanosecond !== 789) throw 4;
    return settled.epochMilliseconds;
}
"#;
    let mut program = Program::checked(source, "temporal.ts");
    program.stress_collection(true);
    assert_eq!(program.throwing("run", 120.0), (119.0, 0));
    program.stress_collection(false);
    for _ in 0..2 {
        assert_eq!(program.throwing("run", 200_000.0), (199_999.0, 0));
        assert!(program.memory_bytes() <= 512 * 1024);
    }
}

#[test]
fn frame_storage_is_released_on_exception_and_finalizer_paths() {
    let source = r#"
interface Cell { value: number }
function inspect(cell: Cell) {
    let result = 0;
    for (let i = 0; i < 3; i++) result = result + cell.value;
    return result;
}
function fail(n: number) {
    const cell: Cell = { value: n };
    try { if (n > 0) throw n; return inspect(cell); }
    finally { if (inspect(cell) < 0) throw 77; }
}
export function run(n: number) {
    let total = 0;
    for (let i = 0; i < n; i++) {
        try { total = total + fail(i); } catch (error) { total = total + 1; }
    }
    return total;
}
"#;
    let mut program = Program::checked(source, "frame-throws.ts");
    program.stress_collection(true);
    assert_eq!(program.throwing("run", 120.0), (119.0, 0));
    for counter in [Counter::LiveBytes, Counter::Pins, Counter::Roots] {
        assert_eq!(
            program.counter(counter),
            0,
            "completed task retained {counter:?}"
        );
    }
}

#[test]
fn text_encoder_evaluates_the_receiver_and_arguments_in_order() {
    let mut program = Program::new(
        r#"
let order = 0;
function encoder() { order = order * 10 + 1; return new TextEncoder(); }
function input(n: number) { order = order * 10 + n; return 'é'; }
export function run(): number {
  const bytes = encoder().encode(input(2), input(3));
  const empty = new TextEncoder().encode();
  return order * 100 + bytes.length * 10 + empty.length;
}
"#,
    );
    assert_eq!(program.call("run", &[]).0[0].unwrap_f64(), 12320.0);
}

#[test]
fn incremental_decoder_copies_only_pending_bytes_and_survives_collection() {
    let source = r#"
export async function run(n: number): Promise<number> {
    const decoder = new TextDecoder('utf-8', { fatal: true });
    const alias = decoder;
    const complete = new Uint8Array([65, 0xc3, 0xa9, 0xf0, 0x9f, 0x99, 0x82]);
    const stable = decoder.decode(complete);
    complete.fill(66);
    const head = new Uint8Array([0xf0, 0x9f]);
    const before = decoder.decode(head, { stream: true });
    head.fill(65);
    for (let i = 0; i < n; i++) {
        const garbage = 'temporary:' + i;
        if (garbage.length < 5) throw new Error('bad string');
    }
    await Promise.resolve(n);
    const result = alias.decode(new Uint8Array([0x99, 0x82]));
    return before.length + result.length + result.codePointAt(0) + (stable === 'Aé🙂' ? 7 : -1);
}
"#;
    let mut program = Program::checked(source, "decoder.ts");
    program.stress_collection(true);
    assert_eq!(program.throwing("run", 120.0), (128586.0, 0));
    for counter in [Counter::LiveBytes, Counter::Pins, Counter::Roots] {
        assert_eq!(
            program.counter(counter),
            0,
            "completed decoder task retained {counter:?}"
        );
    }
}

#[test]
fn finite_variant_graphs_survive_forced_collection_and_checked_json() {
    let source = r#"
type Value = { tag: 'empty' } | { tag: 'number', val: number } | { tag: 'text', val: string } | { tag: 'point', val: { x: number, label: string } };
let retained: Value = { tag: 'point', val: { x: 9, label: 'retained' } };
function make(n: number): Value {
    if (n % 3 === 0) return { tag: 'number', val: n };
    if (n % 3 === 1) return { tag: 'text', val: 'value:' + n };
    return { tag: 'point', val: { x: n, label: 'point:' + n } };
}
export function run(n: number) {
    let value: Value = { tag: 'empty' };
    for (let i = 0; i < n; i++) value = make(i);
    const parsed: Value = JSON.parse('{"tag":"point","val":{"x":7,"label":"json"}}');
    let total = 0;
    if (retained.tag === 'point') total = retained.val.x + retained.val.label.length;
    if (parsed.tag === 'point') total = total + parsed.val.x;
    if (value.tag === 'number') total = total + value.val;
    if (value.tag === 'text') total = total + value.val.length;
    if (value.tag === 'point') total = total + value.val.x;
    if (JSON.stringify(parsed) !== '{"tag":"point","val":{"x":7,"label":"json"}}') throw new Error('serialization');
    try {
        const bad: Value = JSON.parse('{"tag":"number","val":null}');
        return -1;
    } catch (error) { if (!(error instanceof TypeError)) return -2; }
    try {
        const bad: Value = JSON.parse('{"tag":"unknown"}');
        return -3;
    } catch (error) { if (!(error instanceof TypeError)) return -4; }
    return total;
}
"#;
    let mut program = Program::checked(source, "variants.ts");
    program.stress_collection(true);
    for n in [3000.0, 3001.0, 3002.0] {
        let expected = 24.0 + if n == 3002.0 { 10.0 } else { n - 1.0 };
        assert_eq!(program.throwing("run", n), (expected, 0));
    }
    assert!(
        program.counter(Counter::LiveBytes) < 4096,
        "discarded variant payloads remained live"
    );
}

#[test]
fn closed_number_string_values_preserve_tags_equality_and_checked_json() {
    let source = r#"
interface Item { value?: number | string | null; }
function text(value: number | string): string {
    if (typeof value === 'string') return value;
    return JSON.stringify(value);
}
function size(value: number | string): number {
    if (typeof value === 'number') { return value + 1; }
    else { return value.length; }
}
function same(a: number | string, b: number | string) { return a === b; }
function isSame(a: number | string, b: number | string) { return Object.is(a, b); }
let retained: Item = {};
export function run(n: number) {
    const absent: Item = {};
    const nil: Item = {value: null};
    if (typeof absent.value !== 'undefined' || typeof nil.value !== 'object') return -1;
    const nullableText: string | null = null;
    if (!Object.is(nullableText, null) || Object.is(nullableText, undefined)) return -12;
    if (!Object.is(absent.value, undefined) || !Object.is(nil.value, null)) return -13;
    const values: (number | string)[] = [n, 'é😀'];
    if (text(values[0]) !== '7' || text(values[1]) !== 'é😀') return -2;
    if (!same('abc', 'a' + 'bc') || same(7, '7') || same(NaN, NaN) || !same(0, -0)) return -3;
    if (!isSame(NaN, NaN) || isSame(0, -0) || !isSame(-0, -0) || !Object.is(values[0], 7)) return -14;
    const dynZero = JSON.parse('-0');
    if (Object.is(dynZero, 0) || !Object.is(dynZero, -0)) return -15;
    const parsed: Item = JSON.parse('{"value":"ok"}');
    if (typeof parsed.value !== 'string') return -4;
    if (JSON.stringify(parsed) !== '{"value":"ok"}') return -5;
    if (JSON.stringify(values) !== '[7,"é😀"]') return -6;
    if (String(values[0]) !== '7' || String(values[1]) !== 'é😀') return -7;
    if (values[0] !== 7 || values[1] !== 'é😀') return -8;
    let sum = 0;
    for (let i = 0; i < 3000; i++) {
        const item: Item = {value: i};
        retained = item;
        if (typeof item.value === 'number') sum += item.value;
    }
    if (retained.value !== 2999) return -9;
    try { const bad: Item = JSON.parse('{"value":true}'); return -10; }
    catch (error) { if (!(error instanceof TypeError)) return -11; }
    return size(values[0]) + size(values[1]) + sum;
}
"#;
    let mut program = Program::checked(source, "number-string.ts");
    program.stress_collection(true);
    assert_eq!(program.throwing("run", 7.0), (4_498_510.0, 0));
    assert!(program.counter(Counter::LiveBytes) < 4096);
}

#[test]
fn allocation_free_calls_do_not_collect_or_reserve_root_slots() {
    let mut program = Program::checked(
        r#"
function leaf(n: number) { if (n < 0) return -n; return n + 1; }
function step(n: number) { return leaf(n) + 2; }
export function run(n: number) {
  let sum = 0;
  for (let i = 0; i < n; i++) sum += step(i);
  return sum;
}
"#,
        "no-gc-calls.ts",
    );
    program.stress_collection(true);
    assert_eq!(program.number("run", 1000.0), 502_500.0);
    for (counter, expected) in [
        (Counter::Allocations, 0),
        (Counter::Collections, 1),
        (Counter::Roots, 0),
        (Counter::RootSlots, 0),
    ] {
        assert_eq!(program.counter(counter), expected, "{counter:?}");
    }
}

#[test]
fn nested_root_stack_growth_preserves_caller_objects_and_unwinds() {
    let mut program = Program::checked(
        r#"
interface Cell { value: number }
export function read(cell: Cell) { if (cell.value < 0) throw new RangeError('negative'); return cell.value; }
function descend(n: number, fail: boolean): number {
  const cell = { value: n };
  if (n === 0) { if (fail) throw new RangeError("bottom"); return read(cell); }
  try { return descend(n - 1, fail) + read(cell); }
  catch (e) { return read(cell) + 1000; }
}
export function run(n: number) {
  const a = descend(n, false);
  const b = descend(n, true);
  return a + b;
}
"#,
        "root-stack.ts",
    );
    program.stress_collection(true);
    for n in [64.0, 120.0, 64.0] {
        assert_eq!(program.number("run", n), n * (n + 1.0) + 1000.0);
        for counter in [Counter::LiveBytes, Counter::Pins, Counter::Roots] {
            assert_eq!(program.counter(counter), 0, "retained {counter:?}");
        }
    }
}

#[test]
fn non_error_messages_remain_collectible() {
    let mut program = Program::checked(
        r#"
export function run(n: number) {
  let sum = 0;
  for (let i = 0; i < n; i++) {
    try { throw i; }
    catch (error) { sum += String(error).length; }
  }
  return sum;
}
"#,
        "non-error-message.ts",
    );
    program.stress_collection(true);
    assert_eq!(program.throwing("run", 1000.0), (2_890.0, 0));
    program.stress_collection(false);
    assert_eq!(program.throwing("run", 200_000.0), (1_088_890.0, 0));
    assert!(program.memory_bytes() <= 512 * 1024);
    for counter in [Counter::LiveBytes, Counter::Roots] {
        assert_eq!(program.counter(counter), 0, "retained {counter:?}");
    }
}

#[test]
fn compilation_preserves_root_and_async_frame_order() {
    let source = r#"
function trimmed(s:string) { return s.trim(); }
function upper(s:string) { return s.toUpperCase(); }
function lower(s:string) { return s.toLowerCase(); }
export async function run(n:number):Promise<number> {
    const a = trimmed(" A" + n + " ");
    const b = upper("b" + n);
    const c = lower("C" + n);
    const d = await Promise.resolve(a + b);
    return a.length + b.length + c.length + d.length + 3;
}
"#;
    let compile = || {
        perry_wit::compiler::compile_core_with_memory_checks(source, "root-order.ts")
            .expect("source compiles")
    };
    let wasm = compile();
    for _ in 0..16 {
        assert!(
            wasm == compile(),
            "identical source must emit identical Wasm"
        );
    }
    let mut program = Program::from_wasm(wasm);
    program.stress_collection(true);
    assert_eq!(program.number("run", 1.0), 13.0);
}

#[test]
fn promoted_record_arguments_eliminate_temporaries_and_stay_fresh_when_aliases_mutate() {
    let mut program = Program::checked(
        r#"
interface Cell { value: number }
let saved: Cell = { value: 0 };
function rounded(n: number) { return { value: Math.floor(n) }; }
function change() { saved.value += 10; return 3; }
function read(cell: Cell, n: number) {
  if (n < 0) return cell.value - n;
  return cell.value + n;
}
function mutated(cell: Cell) {
  const before = cell.value;
  const middle = change();
  return before + middle + cell.value;
}
function escaped(cell: Cell) { saved = cell; return cell; }
export function intrinsic(n: number) {
  let sum = 0;
  for (let i = 0; i < n; i++) sum += rounded(i - 0.25).value;
  return sum;
}
export function promoted(n: number) {
  let sum = 0;
  for (let i = 0; i < n; i++) {
    const cell: Cell = { value: i };
    // A call in a caught region stays a call: promotion can still remove the record.
    try { sum += read(cell, i); } catch (e) { return -1; }
  }
  saved = escaped({ value: 7 });
  return sum + mutated(saved);
}
"#,
        "promoted-record.ts",
    );
    program.stress_collection(true);
    let before = program.counter(Counter::Allocations);
    assert_eq!(program.number("promoted", 1000.0), 999_027.0);
    assert!(program.counter(Counter::Allocations) - before < 10);
    let before = program.counter(Counter::Allocations);
    assert_eq!(program.number("intrinsic", 1000.0), 498_500.0);
    assert_eq!(program.counter(Counter::Allocations) - before, 0);
}

#[test]
fn atomic_helpers_reserve_root_slots_once_per_activation() {
    let wasm = perry_wit::compiler::compile_core_with_memory_checks(
        r#"
export function run(n: number) {
  let text = '';
  let prefix = '';
  for (let i = 0; i < n; i++) {
    if (i === 10) prefix = text;
    text += 'é😀';
  }
  if (prefix !== 'é😀'.repeat(10) || text.charAt(1) !== '😀') return -1;
  return text.length + prefix.length;
}
"#,
        "atomic-roots.ts",
    )
    .expect("source compiles");
    for stress in [false, true] {
        let mut program = Program::from_wasm(wasm.clone());
        program.stress_collection(stress);
        assert_eq!(program.number("run", 30.0), 80.0);
        // The loop's references keep frame slots reserved once, forced collections or not.
        let reserved = program.counter(Counter::RootSlots);
        assert!(
            reserved < 8,
            "root slots reserved per iteration: {reserved}"
        );
        assert_eq!(program.counter(Counter::Roots), 0);
    }
}

#[test]
fn in_module_awaits_preserve_cyclic_loop_values_under_forced_collection() {
    let source = r#"
async function step(n: number): Promise<number> { return await Promise.resolve(n + 1); }
export async function run(n: number) {
  let a = 1; let b = 2; let c = 3;
  const marker = 'é' + String(n) + '😀';
  for (let i = 0; i < n; i++) {
    const old = a; a = b; b = c; c = await step(old + i);
    if (marker[0] !== 'é' || marker[marker.length - 1] !== '😀') throw 1;
  }
  return a * 10000 + b * 100 + c;
}
"#;
    let mut program = Program::checked(source, "async-dispatch.ts");
    program.stress_collection(true);
    for n in [0, 1, 2, 3, 19, 100] {
        let (mut a, mut b, mut c) = (1, 2, 3);
        for i in 0..n {
            (a, b, c) = (b, c, a + i + 1);
        }
        assert_eq!(
            program.throwing("run", f64::from(n)),
            (f64::from(a * 10000 + b * 100 + c), 0)
        );
    }
}

/// Abandoned iterators and insert/delete churn reuse memory; fuel scaling is the
/// `wasi.execution.scaling.collection_churn` conformance contract.
#[test]
fn collection_churn_reuses_memory() {
    let mut churn = Program::new(
        r#"
export function run(n: number): number {
    const s = new Set<number>([0]);
    const m = new Map<number, number>([[0, 0]]);
    for (let i = 0; i < n; i = i + 1) {
        s.values();
        m.values();
        for (const _v of s.values()) break;
        for (const _v of s) break;
        for (const _e of m) break;
        s.add(i + 1);
        s.delete(i + 1);
        m.set(i + 1, i);
        m.delete(i + 1);
    }
    return s.size + m.size;
}
"#,
    );
    assert_eq!(churn.number("run", 128.0), 2.0);
    let warmed = churn.memory_bytes();
    for n in [512.0, 65536.0] {
        assert_eq!(churn.number("run", n), 2.0);
        assert_eq!(churn.memory_bytes(), warmed, "churn of {n} grew memory");
    }
    assert!(warmed <= 65536, "expected one 64 KiB page, got {warmed}");
}

/// Dynamic JSON lookups through computed keys, spread copies and scalar string indexing release
/// everything they allocate, under forced collection.
#[test]
fn json_pointer_lookup_releases_its_storage() {
    let source = r#"
interface Options { extra?: Array<[string, { jsonText: string }]> }
function length(options: Options): number {
    const extra = options.extra;
    if (extra === undefined) return -1;
    return extra[0][0].length + extra[0][1].jsonText.length;
}
export function run(): number {
    const raw = JSON.parse('{"2":2,"0":1,"a":[{"":9}],"0":3}');
    const keys = Object.keys(raw);
    if (keys[0] !== '0' || keys[1] !== '2' || keys[2] !== 'a') return -2;
    const a = raw[keys[2]];
    const first = a['0'];
    const encoded = JSON.stringify(raw);
    if (encoded !== '{"0":3,"2":2,"a":[{"":9}]}') return -6;
    if (JSON.stringify({ ...raw }) !== encoded) return -7;
    if (a['00'] !== undefined) return -3;
    const text = 'é🙂';
    if (text[-1] !== undefined || text[2] !== undefined || text[0.5] !== undefined) return -4;
    if (text[1] !== '🙂') return -5;
    return raw[0] + first[''] + a['length'] + length({extra: [['status', {jsonText: 'ok'}]]});
}
"#;
    let mut program = Program::checked(source, "json-pointer-lookup.ts");
    program.stress_collection(true);
    for _ in 0..3 {
        assert_eq!(program.outcome("run", &[]), (21.0, 0));
        assert_eq!(program.counter(Counter::LiveBytes), 0);
    }
}

#[test]
fn temporal_field_objects_and_legacy_date_parse_survive_collection() {
    let source = r#"
interface Fields {
    year: number; month: number; day: number;
    hour?: number; minute?: number; second?: number;
    millisecond?: number; microsecond?: number; nanosecond?: number;
}
function convert(fields: Fields, options: {overflow?: 'constrain'|'reject'}) {
    return Temporal.PlainDateTime.from(fields, options).toString();
}
function parse(input: string) { return Date.parse(input); }
export function fields() {
    if (Temporal.PlainDateTime.from({year:2024, month:2, day:29, hour:12}, {overflow:'reject'}).toString() !== '2024-02-29T12:00:00') return 1;
    if (Temporal.PlainDateTime.from({year:2024, month:2, day:29, hour:undefined}).toString() !== '2024-02-29T00:00:00') return 2;
    if (convert({year:2024, month:2, day:29, minute:undefined}, {}) !== '2024-02-29T00:00:00') return 3;
    if (convert({year:2024, month:2, day:31, hour:24, minute:-1, second:61, millisecond:1000, microsecond:-1, nanosecond:1001}, {overflow:undefined}) !== '2024-02-29T23:00:59.999000999') return 4;
    if (convert({year:2024.9, month:2.9, day:29.9, hour:12.9, minute:34.9, second:56.9, millisecond:123.9, microsecond:456.9, nanosecond:789.9}, {overflow:'reject'}) !== '2024-02-29T12:34:56.123456789') return 5;
    let errors=0;
    try { convert({year:2024, month:2, day:31}, {overflow:'reject'}); } catch(e) { if(e instanceof RangeError) errors++; }
    try { convert({year:2024, month:2, day:29, hour:24}, {overflow:'reject'}); } catch(e) { if(e instanceof RangeError) errors++; }
    try { convert({year:2024, month:2, day:29, minute:-1}, {overflow:'reject'}); } catch(e) { if(e instanceof RangeError) errors++; }
    try { convert({year:2024, month:2, day:29, nanosecond:NaN}, {}); } catch(e) { if(e instanceof RangeError) errors++; }
    try { convert({year:2024, month:2, day:29, second:Infinity}, {}); } catch(e) { if(e instanceof RangeError) errors++; }
    try { Temporal.PlainDateTime.from('2024-02-29', {overflow:'bad'}); } catch(e) { if(e instanceof RangeError) errors++; }
    try { Temporal.PlainDate.from('2024-02-29', {overflow:'bad'}); } catch(e) { if(e instanceof RangeError) errors++; }
    if(errors!==7) return 6;
    if(Temporal.PlainDateTime.from('2024-02-29T12:34:56.123456789', {overflow:'reject'}).toString() !== '2024-02-29T12:34:56.123456789') return 7;
    const trace:number[]=[];
    function mark(n:number) { trace.push(n); return n; }
    const value=Temporal.PlainDateTime.from({year:mark(2024), ignored:mark(9), month:mark(2), day:mark(31), hour:mark(25), hour:mark(23)}, {ignored:mark(8), overflow:'reject', overflow:'constrain'});
    if(value.toString()!=='2024-02-29T23:00:00' || trace.join(',')!=='2024,9,2,31,25,23,8') return 8;
    const wrapper = Object.defineProperty({}, 'toString', { value() { return `${value}`; } });
    if (`${wrapper}` !== value.toString()) return 9;
    return 0;
}
export function legacy() {
    let errors=0;
    try { Date.parse('Sun, 06 Nov 1994 08:49:37 GMT'); } catch(e) {
        if(e instanceof RangeError && e.message.includes('Unsupported legacy Date string format')) errors++;
    }
    for(const text of ['Sun, 06 Nov 1994 08:49:37 GMT', '11/06/1994', 'November 6, 1994', 'invalid', '']) {
        try { parse(text); } catch(e) { if(e instanceof RangeError && e.message.includes('use an ISO date')) errors++; }
        try { new Date(text); } catch(e) { if(e instanceof RangeError && e.message.includes('use an ISO date')) errors++; }
    }
    if(errors!==11) return 1;
    for(const text of ['2024-13-01', '2024-01-32', '2024-02-', '2024-01-01T25:00Z', '+275760-09-14']) {
        if(!Number.isNaN(parse(text)) || !Number.isNaN(new Date(text).getTime())) return 2;
    }
    if(parse('1994-11-06T08:49:37Z')!==784111777000) return 3;
    if(new Date('1970-01-01T01:00+01:00').getTime()!==0) return 4;
    if(parse('1970')!==0 || parse('1970-01')!==0 || parse('+001970-01-01')!==0) return 5;
    return 0;
}
"#;
    let mut program = Program::checked(source, "date-temporal.ts");
    program.stress_collection(true);
    assert_eq!(program.outcome("fields", &[]), (0.0, 0));
    assert_eq!(program.outcome("legacy", &[]), (0.0, 0));
}

#[test]
fn dynamic_spillover_isolation_and_per_site_hooks() {
    let source = r#"
function aotHelper(prefix: string, fail: boolean): string {
    if (fail) throw new RangeError(prefix + ":boom");
    let a = prefix + "-a";
    let b = prefix + "-b";
    for (let i = 0; i < 3; i++) {
        const tmp = a;
        a = b;
        b = tmp;
    }
    return a + ":" + b;
}

function dynamicWalk(obj: any, failInner: boolean): string {
    const kept = "live-" + String(obj.seed);
    let dead = "ephemeral-" + String(obj.seed);
    if (obj.seed > 0) {
        dead = kept;
    }
    try {
        const fromGetter = String(obj.reenter);
        if (failInner) {
            return aotHelper(fromGetter, true);
        }
        return kept + "|" + dead + "|" + fromGetter;
    } catch (e) {
        if (e instanceof RangeError) {
            return "caught:" + e.message + "|" + kept;
        }
        throw e;
    }
}

function checkedUnwrap(a: string[], i: number, j: number, extra: any): number {
    const p = a[i];
    const q = a[j];
    if (p === undefined) return 7;
    try {
        return p.length + q.length + (extra ? 0 : 1);
    } catch {
        return 11;
    }
}

function deepVmRecurse(n: number, x: any): number {
    if (n <= 0) return x.k;
    return deepVmRecurse(n - 1, x) + 1;
}

export function run(): number {
    // P0: Object.assign into JSON.parse("null") throws TypeError.
    let nullAssignThrew = false;
    try {
        Object.assign(JSON.parse("null"), { x: 1 });
    } catch (e) {
        nullAssignThrew = e instanceof TypeError;
    }
    if (!nullAssignThrew) return 1;

    // AOT -> VM (dynamicWalk / property_read) -> getter -> AOT (aotHelper) -> VM (JSON.stringify).
    const box: any = { seed: 42 };
    Object.defineProperty(box, "reenter", {
        enumerable: true,
        get() {
            const inner = aotHelper("g", false);
            return JSON.stringify({ v: inner });
        },
    });
    const ok = dynamicWalk(box, false);
    if (ok !== 'live-42|live-42|{"v":"g-b:g-a"}') return 2;

    // Exception crossing AOT -> VM catch handler while keeping live roots intact.
    const caught = dynamicWalk(box, true);
    if (caught !== 'caught:{"v":"g-b:g-a"}:boom|live-42') return 3;

    // Exception thrown from getter crossing VM -> AOT catch handler.
    const bad: any = { seed: 7 };
    Object.defineProperty(bad, "reenter", {
        enumerable: true,
        get() {
            throw new TypeError("getter-fail");
        },
    });
    let getterCaught = false;
    try {
        dynamicWalk(bad, false);
    } catch (e) {
        getterCaught = e instanceof TypeError && e.message === "getter-fail";
    }
    if (!getterCaught) return 4;

    // Guarded unwrap recipe must not suppress absence check on a later unguarded unwrap.
    if (checkedUnwrap(["x"], 0, 12, box) !== 11) return 5;

    // Deep recursion across growable VM scratch chunks (exceeds 32 KiB) preserves roots.
    const rec: any = JSON.parse('{"k":0}');
    rec.valueOf = () => 0;
    if (Number(rec) + deepVmRecurse(1200, rec) !== 1200) return 6;

    // Sparse hole in typed array is preserved as undefined by for...of.
    const sparse: number[] = [1, 2, 3];
    delete sparse[1];
    let holes = 0;
    for (const item of sparse) {
        if (item === undefined) holes++;
    }
    if (holes !== 1) return 7;

    // Unrelated prototype mutation does not disrupt typed array loops.
    const proto: any = Object.create(null);
    Object.setPrototypeOf(proto, null);
    const nums: number[] = [10, 20, 30];
    let sum = 0;
    for (const n of nums) sum += n;
    return sum;
}
"#;
    let mut program = Program::checked(source, "bytecode-reentrancy.ts");
    program.stress_collection(true);
    assert_eq!(program.outcome("run", &[]), (60.0, 0));
    let baseline = program.counter(Counter::LiveBytes);
    for _ in 0..3 {
        assert_eq!(program.outcome("run", &[]), (60.0, 0));
        assert_eq!(program.counter(Counter::LiveBytes), baseline);
    }

    // Isolated per-site ToPrimitive / BoxedBuiltin / export-order convergence regressions.
    let isolated_cases = [
        (
            "export-order-proto.ts",
            r#"
export function run() {
    Object.setPrototypeOf(JSON.parse("{}"), null);
    return 1;
}
export function other() {
    return Object.getPrototypeOf(JSON.parse("{}")) === null ? 0 : 1;
}
"#,
        ),
        (
            "computed-index-hook.ts",
            r#"
export function run() {
    const k = { toString() { return "a"; } };
    const a: any = JSON.parse('{"a":10}');
    return a[k] === 10 ? 1 : 0;
}
"#,
        ),
        (
            "computed-literal-and-class-key.ts",
            r#"
let calls = 0;
const k = { toString() { calls++; return "a"; } };
class C { [k]() { return 3; } }
export function run() {
    const o = { [k]: 10, get b() { return 2; } };
    return calls === 2 && (o as any).a === 10 && (new C() as any).a() === 3 ? 1 : 0;
}
"#,
        ),
        (
            "numeric-intrinsic-and-method-args.ts",
            r#"
export function run() {
    const a: any = JSON.parse("{}");
    a.valueOf = () => 4;
    const b: any = JSON.parse("{}");
    b.valueOf = () => 2;
    if (Math.log10(null) !== -Infinity || !Number.isNaN(Math.log2(undefined))) return 0;
    return Math.abs(a) === 4 && "a".repeat(b) === "aa" && "abcd".slice(b) === "cd" ? 1 : 0;
}
"#,
        ),
        (
            "math-min-and-parse-int.ts",
            r#"
export function run() {
    const a: any = JSON.parse("{}");
    a.valueOf = () => 4;
    const s: any = JSON.parse("{}");
    s.toString = () => "17";
    return Math.min(7, a) === 4 && parseInt(s) === 17 ? 1 : 0;
}
"#,
        ),
        (
            "update-property-and-local.ts",
            r#"
export function run() {
    const a: any = JSON.parse("{}");
    a.x = { valueOf() { return 4; } };
    a.x++;
    let v: any = JSON.parse("{}");
    v.valueOf = () => 9;
    v++;
    return a.x === 5 && v === 10 ? 1 : 0;
}
"#,
        ),
        (
            "boxed-builtins-direct.ts",
            r#"
export function run() {
    const n = Reflect.apply(Number, undefined, [{ valueOf() { return 4; } }]);
    const s = Reflect.apply(String.prototype.trim, { toString() { return " a "; } }, []);
    try { String.prototype.toString.call(1); return 0; }
    catch (e) { if (e.message !== "String.prototype.toString requires that 'this' be a String") return 0; }
    try { Boolean.prototype.valueOf.call(1); return 0; }
    catch (e) { if (e.message !== "Boolean.prototype.valueOf requires that 'this' be a Boolean") return 0; }
    return n === 4 && s === "a" ? 1 : 0;
}
"#,
        ),
        (
            "sort-default-element-hook.ts",
            r#"
export function run() {
    const x: any = JSON.parse("{}");
    x.toString = () => { throw new Error("hook"); };
    try { [x, x].sort(); return 0; } catch (e) { return e.message === "hook" ? 1 : 0; }
}
"#,
        ),
        (
            "sort-comparator-return-hook.ts",
            r#"
export function run() {
    const x: any = JSON.parse("{}");
    const a = [2, 1];
    a.sort((p, q) => { x.valueOf = () => p - q; return x; });
    return a[0] === 1 ? 1 : 0;
}
"#,
        ),
        (
            "array-from-length-hook.ts",
            r#"
export function run() {
    const x: any = JSON.parse("{}");
    x.valueOf = () => 4;
    return Array.from({ length: x }).length === 4 ? 1 : 0;
}
"#,
        ),
        (
            "buffer-and-dataview-hooks.ts",
            r#"
export function run() {
    const x: any = JSON.parse("{}");
    x.valueOf = () => 4;
    return new ArrayBuffer(x).byteLength === 4 && new DataView(new ArrayBuffer(8), x).byteOffset === 4 ? 1 : 0;
}
"#,
        ),
        (
            "uint8array-multi-arg-getter.ts",
            r#"
export function run() {
    const x: any = JSON.parse("{}");
    Object.defineProperty(x, "length", { get() { return 2; } });
    return new Uint8Array(x, 0).length === 2 ? 1 : 0;
}
"#,
        ),
        (
            "uint8array-set-loop-narrowed-source.ts",
            r#"
function exact(n) { if (n > 5) return null; const b = new Uint8Array(n); b[0] = n; return b; }
function next(n) { const header = exact(1); if (header === null) return null; return exact(n); }
function put(m) { const body = new Uint8Array(4); body.set(m, 1); return body[1]; }
export function run() {
    let total = 0;
    for (let m = next(1); m !== null; m = next(m.length + 10)) total += put(m);
    return total === 1 ? 1 : 0;
}
"#,
        ),
        (
            "response-status-hooks.ts",
            r#"
export function run() {
    const x: any = JSON.parse("{}");
    x.valueOf = () => 201;
    return new Response(null, { status: x }).status === 201 && Response.json(1, { status: x }).status === 201 ? 1 : 0;
}
"#,
        ),
        (
            "date-nullable-string-null.ts",
            r#"
export function run() {
    const a: (string | null)[] = [null];
    return new Date(a[0]).getTime() === 0 ? 1 : 0;
}
"#,
        ),
        (
            "nested-tojson-stringify.ts",
            r#"
export function run() {
    const child = { x: 1 };
    Object.defineProperty(child, "toJSON", { value() { return 5; } });
    return JSON.stringify({ child }) === '{"child":5}' ? 1 : 0;
}
"#,
        ),
        (
            "unrelated-assign-map-loop.ts",
            r#"
export function other(): number {
    const d = JSON.parse("{}");
    const src = { x: 1 };
    Object.assign(d, src);
    return d.x;
}
export function run() {
    const maps = [new Map([[1, 7]])];
    for (const m of maps) return m.get(1) === 7 ? 1 : 0;
    return 0;
}
"#,
        ),
    ];
    for (name, case_source) in isolated_cases {
        let mut case_prog = Program::checked(case_source, name);
        let (values, _) = case_prog.call("run", &[]);
        assert_eq!(values[0].unwrap_f64(), 1.0, "case {name}");
        if values.len() == 2 {
            assert_eq!(values[1].unwrap_i32(), 0, "case {name}");
        }
    }
    for (name, async_source) in [
        (
            "mixed-promise-all.ts",
            r#"
export async function run(): Promise<number> {
    const meta = Object.assign({}, { label: "a" });
    return (await Promise.all([1, meta.label])).join(",") === "1,a" ? 1 : 0;
}
"#,
        ),
        (
            "mixed-promise-race.ts",
            r#"
export async function run(): Promise<number> {
    Object.assign({}, {});
    return String(await Promise.race([1, "a"])) === "1" ? 1 : 0;
}
"#,
        ),
        (
            "typed-promise-mixed-dynamic.ts",
            r#"
export async function run(): Promise<number> {
    const all = (await Promise.all([Promise.resolve(1), JSON.parse("2")])).join(",");
    const race = String(await Promise.race([Promise.resolve(1), JSON.parse("2")]));
    return all === "1,2" && race === "1" ? 1 : 0;
}
"#,
        ),
    ] {
        let mut case_prog = Program::checked(async_source, name);
        let (values, _) = case_prog.call("run", &[]);
        assert_eq!(values[0].unwrap_f64(), 1.0, "case {name}");
        if values.len() == 2 {
            assert_eq!(values[1].unwrap_i32(), 0, "case {name}");
        }
    }

    // An unrelated export using Object.defineProperty + dynamic JSON.stringify must not spill
    // runtime.ts stringify into a sibling typed export calling JSON.stringify({ n }).
    let isolated_exports = r#"
export function dynamicExport(): number {
    const o: any = JSON.parse('{"a":2}');
    Object.defineProperty(o, "x", { enumerable: true, get() { return 1; } });
    return JSON.stringify(o) === '{"a":2,"x":1}' ? 1 : 0;
}
export function typedExport(n: number): number {
    return JSON.stringify({ n }).length;
}
"#;
    let mut isolated = Program::new(isolated_exports);
    assert_eq!(isolated.outcome("dynamicExport", &[]), (1.0, 0));
    assert_eq!(
        isolated.outcome("typedExport", &[wasmtime::Val::F64(42.0f64.to_bits())]),
        (8.0, 0)
    );
    let wat = wasmprinter::print_bytes(&isolated.wasm).expect("disassemble wasm");
    let typed_wat = wat
        .split("(func $typedExport ")
        .nth(1)
        .and_then(|s| s.split("\n  (func ").next())
        .expect("typedExport wasm");
    assert!(
        typed_wat.contains("call $std_json_stringify"),
        "typedExport should lower JSON.stringify({{ n }}) natively:\n{typed_wat}"
    );
    assert!(
        !typed_wat.contains("perry_module_0_stringify"),
        "typedExport should not call runtime.ts stringify:\n{typed_wat}"
    );
}
