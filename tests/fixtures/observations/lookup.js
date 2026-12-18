function read(value) { return value.index }
function copy(value) { return value.index }

function lookup(shared, change) {
    const hit = /(?<part>b)/.exec("abc")
    const plain = ["b"]
    plain.index = 4
    const alias = hit
    const saved = read(hit)
    const groups = hit.groups
    const target = change ? alias : plain
    target.index = 9
    alias.groups = { part: "x" }
    if (groups === hit.groups || groups.part !== "b" || hit.groups.part !== "x") return -1
    const after = shared ? read(hit) : copy(hit)
    if (saved !== 1 || after !== (change ? 9 : 1)) return -2
    if ((shared ? read(plain) : copy(plain)) !== (change ? 4 : 9) || hit.input !== "abc") return -3
    delete alias.index
    if (read(hit) !== undefined || Object.hasOwn(hit, "index")) return -4

    let calls = 0
    Object.defineProperty(alias, "index", {
        get() { return this.length + ++calls },
        configurable: true
    })
    const child = Object.create(hit)
    Object.defineProperty(child, "length", { value: 12 })
    if (read(child) !== 13 || Reflect.get(hit, "index", plain) !== 3 || calls !== 2) return -5
    Object.defineProperty(child, "index", { value: undefined, configurable: true })
    if (read(child) !== undefined || calls !== 2) return -21
    delete child.index
    if (read(child) !== 15 || calls !== 3) return -22
    if (Array.prototype.length !== 0) return -23

    let order = ""
    function receiver(pattern) { order += "r"; return pattern.exec("abc") }
    function key() { order += "k"; return "index" }
    if (receiver(/x/)?.[key()] !== undefined || order !== "r") return -6
    try { receiver(/x/)[key()]; return -7 }
    catch (error) { if (!(error instanceof TypeError) || order !== "rrk") return -8 }
    if (receiver(/c/)[key()] !== 2 || order !== "rrkrk") return -9
    return after
}

export function run() {
    const shared = lookup(true, true)
    if (shared !== 9) return shared
    if (lookup(true, false) !== 1) return -10
    if (lookup(false, true) !== 9) return -11
    if (lookup(false, false) !== 1) return -12

    let calls = 0
    const failure = {}
    function key() {
        calls++
        return { toString() { calls += 10; throw failure } }
    }
    try { JSON.parse("null").index; return -19 }
    catch (error) { if (!(error instanceof TypeError) || !error.message.includes("index")) return -20 }
    try { null[key()]; return -17 }
    catch (error) { if (!(error instanceof TypeError) || calls !== 1) return -18 }
    calls = 0
    try { JSON.parse("null")[key()]; return -13 }
    catch (error) { if (!(error instanceof TypeError) || calls !== 1) return -14 }
    try { JSON.parse("{}")[key()]; return -15 }
    catch (error) { if (error !== failure || calls !== 12) return -16 }
    return 9
}
