export function run(change: number): number {
    const box: { item?: string } = { item: "present" }
    const alias = change ? box : { item: "other" }
    const source = [1]
    const key: any = change < 0 ? "unrelated" : Symbol.iterator
    function open() {
        return {
            next() {
                alias.item = undefined
                return { value: 7, done: false }
            }
        }
    }
    class Install {
        constructor(view: any) { Object.defineProperty(view, key, { value: open }) }
    }
    new Install(source)
    if (box.item !== undefined) {
        for (const _ of source) return (box.item ?? "x").length
    }
    return -1
}
