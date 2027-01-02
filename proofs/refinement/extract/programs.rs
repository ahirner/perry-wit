//! Programs in the source fragment of the validator, and syntax outside of it.

use super::loops;

/// A closure that another closure loads from a cell.
pub(super) const INDIRECT: &str = "export function run(n: number): number {
    let t = n;
    const indirect = () => read;
    const read = () => t;
    t = t + 1;
    return indirect()();
}";

pub(super) const AFTER_EFFECT: &str = "let seen = 0;
    function mark(n: number): void { seen = n; }
    function fail(n: number): void { mark(n); throw n; }
    export function run(n: number): void { mark(1); fail(n); }";

pub(super) const CAUGHT: &str = "function fail(n: number): number {
        if (n > 0) throw n;
        return n;
    }
    export function run(n: number): number {
        try { return fail(n); } catch { return 3; }
    }";

pub(super) const VALID: &[&str] = &[
    loops::WHILE,
    loops::CALLER,
    loops::FOR,
    loops::VALUE,
    loops::FRESH,
    loops::OUTER,
    loops::VAR,
    "export function forever(): void { while (true) {} }",
    "export function once(n: number): number { for (let i = n; i > 0; i--) return i; return 0; }",
    AFTER_EFFECT,
    "let seen = 0;
    function mark(n: number): void { seen = n; }
    function fail(n: number): void { mark(n); if (n > 0) throw n; }
    export function run(n: number): void { mark(1); fail(n); mark(2); }",
    CAUGHT,
    "function fail(n: number): number { if (n > 0) throw n; return 2; }
    export function run(n: number) {
        try { return fail(n); } catch (e) { return e; }
    }",
    "export function empty(a: boolean) { return a ? {} : {}; }",
    "export function reordered(a: boolean, b: boolean) {
        return a ? { first: b, second: a } : { second: b, first: a };
    }",
    "export function $f(x: boolean) { const r = {x}; return r.x; }",
    "export function café(x: boolean) { const r = {x}; return r.x; }",
    "function inner(x: boolean) { return x; } export { inner as $outer };",
    "export function folded(a: boolean) { return 2 < 3 ? a : 0 === -0; }",
    "export function converted(a: string, b: bigint) { return { a: !a, b: b ? -b : b }; }",
    "function choose(x): number { return x ? 1 : 2; }
    export function run(a: boolean): number { return choose({ k: a }) + choose(3); }",
    "function is(x): boolean { return x === true; }
    function eq(x, y): boolean { return x === y; }
    export function run(a: boolean): boolean { return is(a) ? is(3) : eq(a, 1) ? eq(a, a) : a; }",
    "function size(x): number { return x ? 1 : 0; }
    export function run(a: string): number { return size(a) + size(null) + size(undefined); }",
    "export function assigned(n: number): number {
        let s = 0;
        if (n > 2) { s = n; } else { s = s + 1; }
        return s;
    }",
    "export function early(a: boolean, n: number): number {
        let r = n;
        if (a) { r = r + 1; if (n > 3) return r; }
        r = r * 2;
        return r;
    }",
    "export function written(a: number): number {
        const o = { x: a, y: 2 };
        o.x = a + 1;
        return o.x;
    }",
    "function raise(o: { x: number }): void { o.x = o.x + 1; }
    export function shared(a: number): number { const o = { x: a }; raise(o); return o.x; }",
    "export function logical(a: boolean, b: boolean): boolean { return a && b || !a; }",
    "export function joined(s: string, t: string): string { return s || t ? s : t; }",
    "const twice = (n: number): number => n * 2;
    function pick() { return twice; }
    export function run(n: number): number { return pick()(n) + twice(n); }",
    "function check(n: number): void { if (n > 3) throw new Error('large'); }
    export function run(n: number): number { const test = (): void => check(n); test(); return n; }",
    "let trace = 0;
    function mark(n: number): number { trace = trace * 3 + n; return trace; }
    export function ordered(n: number): number {
        let x = n;
        mark(x);
        const y = x + (x = mark(2));
        return y - x;
    }",
    "function adder(n: number) { return (x: number): number => x + n; }
    export function run(a: number): number { return adder(a)(3); }",
    "function counter(): () => number { let c = 0; return () => { c = c + 1; return c; }; }
    export function run(): number { const next = counter(); next(); return next(); }",
    "export function run(n: number): number {
        let t = 1;
        const add = (x: number): number => { t = t + x; return t; };
        add(n);
        return add(2) + t;
    }",
    "export function parameters(a: number, b: number): number {
        const difference = (): number => a - b;
        a = 1;
        b = 2;
        return difference();
    }",
    "function twice(n: number): number { return n * 2; }
    function make(n: number) { return { f: twice, x: n }; }
    export function run(n: number): number { const r = make(n); const f = r.f; return f(r.x); }",
    "function twice(n: number): number { return n * 2; }
    let f = twice;
    export function run(n: number): number { f = twice; return f(n); }",
    "function limit(options): number { return options.end ?? options.start; }
    export function run(n: number): number { return limit({ start: n }) + limit({ start: 2, end: n }); }",
    "export function run(n: number): number {
        let t = n;
        const unused = (): number => t;
        t = t + 1;
        return t;
    }",
    "export function early(n: number): number {
        const read = (): number => t;
        let t = n;
        return read();
    }",
    "export function uninitialized(n: number): number {
        const read = () => t;
        const x = read();
        let t = n;
        return x;
    }",
    "export function either(a: boolean, n: number): number {
        const read = (): number => t;
        if (a) { return read(); }
        let t = n;
        t = t + 1;
        return read();
    }",
    "export function undefinedIsInitialized(n: number): boolean {
        const read = (): number | undefined => t;
        let t: number | undefined;
        const r = read() === undefined;
        t = n;
        return r;
    }",
    "export function unusedEarly(n: number): number {
        const unused = (): number => t;
        let t = n;
        t = t + 1;
        return t;
    }",
    "export function distinct(n: number): number {
        let t = n;
        let u = n * 2;
        const unused = (): number => t;
        const live = (): number => u;
        t = t + 1;
        u = u + t;
        return live() - t;
    }",
    "export function itself(n: number): number { const r = t; let t = n; return r + t; }",
    "export function unassigned(n: number): number {
        const read = () => t;
        let t;
        return read() === undefined ? n : 0;
    }",
    INDIRECT,
    "export function recursive(n: number): number {
        const count = (k: number): number => k < 1 ? 0 : 1 + count(k - 1);
        return count(n);
    }",
];

/// The last function of each program uses syntax that the capture must recognize as unsupported.
pub(super) const UNSUPPORTED: [&str; 8] = [
    "export function computed(a: boolean) { return { [a ? 'x' : 'y']: a }; }",
    "export function prototype(a: { x: number }) { return { __proto__: a }; }",
    "export function inherited(a: { x: number }) { const o: any = { x: 1 }; o.__proto__ = a; return o.x; }",
    "export function indexed(a: { x: number }) { const o: any = { x: 1 }; o['__proto__'] = a; return o.x; }",
    "export async function pending() { return 1; }",
    "export function defaulted(a: number, b: number = a) { return b; }",
    "function count(...xs: unknown[]): number { return xs.length; }
    export function counted(a: number): number { return count(a, undefined); }",
    "export function redeclared(a: boolean): number { var x = 0; if (a) { var x = 1; } return x; }",
];

pub(super) fn flat(statements: usize) -> String {
    let unused = "true; ".repeat(statements - 1);
    format!("export function flat(x: boolean) {{ {unused} return x; }}")
}

/// Shared terms keep the first two linear. Separate decision trees would need `2^60` leaves.
pub(super) fn large() -> [String; 3] {
    let flags: Vec<_> = (0..60).map(|i| format!("p{i}")).collect();
    let params: Vec<_> = flags.iter().map(|p| format!("{p}: boolean")).collect();
    let params = params.join(", ");
    let steps: Vec<_> = flags
        .iter()
        .map(|p| format!("if ({p}) {{ n = n + 1; }}"))
        .collect();
    [
        format!(
            "export function parity({params}): boolean {{ return {}; }}",
            flags.join(" === ")
        ),
        format!(
            "export function steps({params}): number {{ let n = 0; {} return n; }}",
            steps.join(" ")
        ),
        flat(super::hir::LONGEST),
    ]
}
