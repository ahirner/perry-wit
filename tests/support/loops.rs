//! Loops that the validator proves and that Node runs. Each program exports one function from a
//! number to a number.

/// Every iteration has its own `i`. The closure keeps the one of the second iteration.
pub(crate) const FRESH: (&str, &str) = (
    "fresh",
    "export function fresh(n: number): number {
        let f: (() => number) | undefined;
        for (let i = 0; i < n; i++) { if (i === 2) f = () => i; i = i + 1; }
        return f ? f() : -1;
    }",
);

/// All iterations have one `i`, and the closure reads its last value.
pub(crate) const SHARED: (&str, &str) = (
    "sharedLet",
    "export function sharedLet(n: number): number {
        let f: (() => number) | undefined;
        let i = 0;
        for (i = 0; i < n; i++) { if (i === 2) f = () => i; }
        return f ? f() : -1;
    }",
);

pub(crate) const LOOPS: &[(&str, &str)] = &[
    FRESH,
    (
        "total",
        "export function total(n: number): number {
            let s = 0;
            let i = 0;
            while (true) {
                i = i + 1;
                if (i > n) break;
                if (i === 3) continue;
                s = s + i;
            }
            return s;
        }",
    ),
    (
        "leaves",
        "export function leaves(n: number): number {
            let s = 0;
            for (let i = 0; i < n; i++) {
                if (s > 9) return i;
                if (i === n - 3) throw s;
                s += i;
            }
            return -s;
        }",
    ),
    (
        "calls",
        "let seen = 0;
        function mark(n: number): number { if (n > 6) throw n; seen = seen * 3 + n; return seen; }
        export function calls(n: number): number {
            let i = 0;
            do { mark(i); i++; } while (i < n);
            return seen;
        }",
    ),
    (
        "nested",
        "export function nested(n: number): number {
            let s = 0;
            outer: for (let a = 0; a < n; a++) {
                for (let b = 0; b < n; b++) {
                    if (b > a) continue outer;
                    if (a * b > 9) break outer;
                    s = s * 2 + b;
                }
            }
            return s;
        }",
    ),
    (
        "decreasing",
        "export function decreasing(n: number): number {
            let s = 0;
            for (; n-- > 0;) { s = s + --n; }
            return s;
        }",
    ),
    (
        "distinct",
        "export function distinct(n: number): number {
            let first: (() => number) | undefined;
            let last: (() => number) | undefined;
            for (let i = 0; i < n; i++) {
                const read = (): number => i;
                if (i === 0) first = read;
                last = read;
                i = i + 1;
            }
            return (first ? first() : -1) * 100 + (last ? last() : -1);
        }",
    ),
    (
        "sharedVar",
        "export function sharedVar(n: number) {
            let f: (() => number | undefined) | undefined;
            for (let i = 0; i < n; i++) { var h = i; if (i === 2) f = () => h; }
            return f ? f() : -1;
        }",
    ),
    SHARED,
];
