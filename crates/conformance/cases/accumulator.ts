function power(count: number, value: number): number {
  while (count > 0) {
    value = value * 3
    count--
  }
  return value
}
function scale(value: number): number {
  return value * 4294967296
}
const wide = parseInt("9007199254740992")
const low = [1, 2].map((n) => scale(scale(n | 0)))
console.log(power(41, 1), 6 & 3)
console.log(low.join(), scale(scale(5 & 7)), Math.max(scale(3 | 0), 1))
console.log(wide * 4096, wide * -4096, wide * wide, -wide - wide * 1024)
