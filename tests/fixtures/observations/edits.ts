const install = (target: any, key: string, get: () => unknown) => Object.defineProperty(target, key, { configurable: true, get });

export function inheritedGetter(): number {
    const state: { v: string | null } = { v: "a" };
    const row: { x?: number; y: number } = { y: 1 };
    Object.setPrototypeOf(row, { get x() { state.v = null; return 2; } });
    if (state.v === null) return -1;
    const read = row.x;
    return state.v === null ? read! : -2;
}

export function sharedLayout(): number {
    const own: any = { x: 2 }, other: any = { x: 4, y: 3 };
    const pick = (first: boolean) => first ? own : other;
    install(own, "y", () => 5);
    return 10 * pick(true).y + pick(false).y;
}

export function emptyLiteral(): number {
    const rows = new Map<string, any>();
    const mark = (key: string, side: string) => {
        if (!rows.has(key)) rows.set(key, {});
        rows.get(key)[side] = 1;
    };
    const pick = (first: boolean) => first ? rows.get("a") : { error: 4 };
    mark("a", "left");
    install(pick(false), "error", () => 7);
    mark("a", "right");
    return Object.keys(rows.get("a")).length;
}

export function hole(): number {
    let kept: any = 5;
    const row = [1, 2];
    kept = row;
    kept.length = 3;
    return row.length + (2 in row ? 10 : 0);
}

export function computedKey(named: number): number {
    const row = { xy: "a" };
    const put = (view: any, key: string) => { view[key] = 4; };
    put(row, named ? "xy" : "z");
    return typeof row.xy === "number" ? row.xy : row.xy.length;
}

function write(target: any, key: string, value: any) {
    target[key] = value;
}

function forward(put: typeof write, target: any, key: string, value: any, depth: number): any {
    if (depth) return forward(put, target, key, value, depth - 1);
    put(target, key, value);
    return target;
}

export function throughCallback(first: number): number {
    const a = { x: { n: 1 }, y: { n: 3 } };
    const b = { x: { n: 2 }, y: { n: 4 } };
    const value = { n: 5 };
    const alias = forward(write, first ? a : b, "x", value, 2);
    forward(write, b, "y", a.x, 1);
    value.n = 7;
    alias.x.n++;
    return a.x.n * 100 + b.x.n * 10 + b.y.n;
}

export function untypedCallee(kind: number): number {
    const holder: { values: number[] | null } = { values: [1, 2] };
    const callees: any[] = [null, () => {}, (h: any) => { h.values = null; }, (h: any) => { h.values = "four"; }];
    const invoke = (f: any, arg: any) => { f(arg); };
    if (holder.values === null) return 0;
    try {
        invoke(callees[kind], holder);
        return holder.values.length;
    } catch (e) {
        return e instanceof TypeError ? -1 : -2;
    }
}

export function laterJob(): number {
    const holder: { values: number[] | null } = { values: [1, 2] };
    async function clear() { await 0; holder.values = null; }
    if (holder.values === null) return 0;
    clear();
    queueMicrotask(() => { holder.values = null; });
    return holder.values.length;
}

export function parsedMembers(): number {
    const row = JSON.parse('{"x":7,"y":"hi"}') as { x: number; z?: string };
    return ("y" in row ? 1 : 0) + ("z" in row ? 10 : 0) + Object.keys({ ...row }).length;
}

export function builtinSubclass(): number {
    class Sized extends Uint8Array {
        get byteLength() { return 1; }
        indexOf() { return 5; }
        *[Symbol.iterator](): any { yield 9; }
    }
    const bytes: Uint8Array = new Sized([4, 5]);
    let sum = 0;
    for (const byte of bytes) sum += byte;
    return bytes.indexOf(4) * 100 + bytes.byteLength * 10 + sum;
}
