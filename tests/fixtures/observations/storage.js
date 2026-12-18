function replaceField(change) {
    const box = { item: { v: true } }
    const alias = box
    if (change) alias.item = { v: "no" }
    return box.item.v === true ? 1 : box.item.v === "no" ? 9 : -1
}

function replaceObject(change) {
    const box = { item: { v: 1 } }
    const alias = box
    if (change) alias.item = [9]
    return Array.isArray(box.item) ? +box.item[0] : +box.item.v
}

function replaceArray(change) {
    const box = { item: [1] }
    const alias = box
    if (change) alias.item = ["foo"]
    return box.item[0] === "foo" ? 9 : +box.item[0]
}

export function run() {
    const record = { item: { n: 1 } }
    const saved = record.item
    const alias = record
    alias.item = JSON.parse("23")
    if (replaceField(false) !== 1 || replaceField(true) !== 9) return -2
    if (replaceObject(false) !== 1 || replaceObject(true) !== 9) return -3
    if (replaceArray(false) !== 1 || replaceArray(true) !== 9) return -4
    return saved.n === 1 && record.item === 23 ? 23 : -1
}
