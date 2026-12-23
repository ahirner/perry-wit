const items: any = [{ n: 1 }]
items[Symbol.iterator] = () => [7].values()
for (const item of items) console.log(item)
const [first] = items
console.log(first)
