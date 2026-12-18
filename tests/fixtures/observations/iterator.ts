export function run(change: number): number {
    const box: { item?: string } = { item: "present" }
    const other: { item?: string } = { item: "other" }
    const alias = change ? box : other
    const source = new Int32Array([1])
    const key: any = change < 0 ? "unrelated" : Symbol.iterator
    Object.assign(source, {
        [key]() {
            return {
                next() {
                    alias.item = undefined
                    return { value: 7, done: false }
                }
            }
        }
    })
    if (box.item !== undefined) {
        for (const _ of source) return (box.item ?? "x").length
    }
    return -1
}
