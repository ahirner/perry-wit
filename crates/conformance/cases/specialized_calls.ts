let calls = 0;

function f(x: boolean): boolean { return x; }
function f_instance_1(x: boolean): boolean { return !x; }
function suffixed(x: boolean): boolean { return f(x) === f_instance_1(x); }

function same<T>(x: T): T { return x; }
function second<T, U>(_: T, x: U): U { return x; }
function choose<T>(x: T): number { return x ? 1 : 2; }
function deny<T>(x: T): boolean { return !x; }
function present<T>(x: T): boolean { return x ? true : false; }
function record<T>(x: T): number { calls += x === undefined ? 0 : 1; return calls; }

function relay<T>(x: T): number { return record(x); }
function unread(a: number): number { return second(a + 1, a); }
function mixed(a: boolean, n: number): number { return same(a) ? same(n) : choose(a) + choose(n); }

console.log("specialized-calls", f(true), f_instance_1(true), suffixed(true), unread(3));
console.log(relay(true), relay(4), relay({ k: 1 }), relay(undefined));
console.log(mixed(true, 5), mixed(false, 0), deny(0), deny("text"), deny(false));
console.log(present({ k: 1 }));
