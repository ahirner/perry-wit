function scale(n: number, value: number): number {
    while (n > 0) {
        value = value * 3
        n--
    }
    return value
}
console.log(scale(41, 1), 6 & 3)
