const table = {
    plus(a: number, b: number) { return this === table ? 10 * a + b : -1 },
    minus(a: number, b: number) { return this === table ? a - b : -2 }
}

export function run(flag: number): number {
    function bump(x: number) { return x + 1 }
    const handlers = [bump]
    const selected = handlers[JSON.parse("0")]
    if (typeof selected !== "function" || selected(4) !== 5) return -17

    const key = flag ? "plus" : "minus"
    const alias = table
    const saved = table.plus
    let order = 0
    function arg(x: number) {
        order = order * 10 + x
        alias.plus = table.minus
        return x
    }
    const before = table[key](arg(5), arg(2))
    const after = table[key](5, 2)
    alias.plus = saved
    if (order !== 52 || before !== (flag ? 52 : 3) || after !== 3) return -1

    let closed = 0
    const source: any = {
        [Symbol.iterator]() { return this },
        next(x?: number) { return { done: false, value: this === source ? x : -2 } },
        throw() { throw 3 },
        return() { throw 4 }
    }
    function* sequence() {
        try { return yield* source }
        finally { closed++ }
    }
    const it = sequence()
    const savedNext = it.next
    const imitation = flag ? Object.create(it) : Object(7)
    if (Reflect.ownKeys(it).length !== 0 || it.valueOf() !== it) return -10
    if (Boolean.prototype.valueOf() !== false || Number.prototype.valueOf() !== 0) return -17
    Object.freeze(it)
    try { Reflect.apply(savedNext, imitation, []); return -11 }
    catch (e) { if (!(e instanceof TypeError)) return -12 }
    it.next()
    source.next = () => { throw 5 }
    source.throw = function(x: number) { return { done: false, value: this === source ? x : -6 } }
    source.return = function(x: number) { return { done: true, value: this === source ? x : -7 } }
    if (it.next(2).value !== 2 || it.throw(3).value !== 3 || closed !== 0) return -8
    const last = it.return(4)
    if (!last.done || last.value !== 4 || closed !== 1) return -9
    function* rows() { yield source; yield table }
    const iter = rows()
    const first: any = iter.next()
    const second: any = iter.next()
    if (first === second || first.value !== source || second.value !== table) return -13
    delete first.done
    Object.defineProperty(first, "value", { get() { return 7 } })
    if ("done" in first || first.value !== 7 || second.done !== false) return -14
    if (Object.keys(second).join() !== "value,done" || second.value !== table) return -15
    const end = iter.next()
    if (!end.done || end.value !== undefined || Object.keys(end).join() !== "value,done") return -16
    return before
}
