function mirrorProps(target, source) {
    for (const key of Reflect.ownKeys(source)) {
        const desc = Object.getOwnPropertyDescriptor(source, key)
        if (!desc.enumerable) continue
        if (!desc.get) { target[key] = desc.value; continue }
        Object.defineProperty(target, key, {
            get() {
                const value = source[key]
                Object.defineProperty(this, key, { value, writable: true, enumerable: true, configurable: true })
                return value
            },
            enumerable: true, configurable: true
        })
    }
}

export function run() {
    let calls = 0
    const source = { version: 4, get schema() { calls++; return { key: "qty" } } }
    const mirror = {}
    mirrorProps(mirror, source)
    if (calls !== 0 || mirror.version !== 4) return -1
    const schema = mirror.schema
    if (mirror.schema !== schema || calls !== 1) return -2

    const executed = []
    const tools = {
        quote: {
            validate(input) { return Number.isInteger(input[schema.key]) },
            execute({qty}) { executed.push(qty) }
        }
    }
    function dispatch(name, json) {
        const tool = tools[name]
        const input = JSON.parse(json)
        if (tool.validate(input)) tool.execute(input)
    }
    dispatch("quote", '{"qty":"invalid"}')
    if (executed.length !== 0) return -3
    dispatch("quote", '{"qty":5}')
    return executed.length === 1 ? executed[0] : -4
}
