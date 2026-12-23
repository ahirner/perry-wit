class Row {
  label: any = 1
}
function yields(...values: any[]) {
  return function (this: any) {
    this.label = "read"
    return values.values()
  }
}
const items: any = [{ n: 1 }]
items[Symbol.iterator] = () => [7, 8].values()
for (const item of items) console.log(item)
const [first, second = 3, third = 4] = items
console.log(first, second, third)
const [head, ...rest] = items
console.log(head, rest.length, rest[0])

const row: any = new Row()
row[Symbol.iterator] = yields("a", "b")
for (const item of row) console.log(item)
console.log(row.label + 1)

const plain: any = { label: 1 }
plain[Symbol.iterator] = yields({ n: 5 })
const [{ n }] = plain
console.log(n, plain.label + 1)

const child: any = { label: 1 }
Object.setPrototypeOf(child, plain)
const [] = child
console.log(child.label + 1)

const shared: any = { value: 1 }
const pair: any = [0]
pair[Symbol.iterator] = () => [shared, shared].values()
const [, alias] = pair
alias.value = { deep: 2 }
console.log(shared.value.deep)
