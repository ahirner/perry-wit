//! The translation witnesses and the component oracle compile the same functions.

pub(super) const WHILE: &str = "function add(x: number, y: number): number { return x + y; }
export function sum(n: number): number {
    let i = 0;
    let s = 0;
    while (i < n) {
        i++;
        if (i === 2) continue;
        if (i === 4) break;
        s = add(s, i);
    }
    return s;
}";

pub(super) const CALLER: &str = "function countdown(n: number): number {
    while (n > 0) n--;
    return n;
}
export function run(n: number): number { return countdown(n); }";

pub(super) const FOR: &str = "let trace = 0;
export function count(n: number): number {
    let s = 0;
    for (let i = 0; i < n; i++) {
        trace = i;
        if (i === 1) continue;
        if (i === 2 && n === 3) return 17;
        if (i === 4) throw i;
        s = s + i;
    }
    return s;
}";

pub(super) const VALUE: &str = "let first: () => number;
export function capture(n: number): void {
    for (let i = 0; i < n; i++) {
        const read = () => i;
        if (i === 0) first = read;
        read();
    }
}";

pub(super) const FRESH: &str = "let first: () => number;
export function capture(n: number): number {
    let total = 0;
    for (let i = 0; i < n; i++) {
        const read = () => i;
        if (i === 0) first = read;
        i = i + 1;
        total = total + read();
    }
    return total;
}";

pub(super) const OUTER: &str = "let first: () => number;
export function capture(n: number): void {
    let i = 0;
    for (; i < n; i++) {
        const read = () => i;
        if (i === 0) first = read;
        read();
    }
}";

pub(super) const VAR: &str = "let first: () => number;
export function capture(n: number): void {
    for (var i = 0; i < n; i++) {
        const read = () => i;
        if (i === 0) first = read;
        read();
    }
}";
