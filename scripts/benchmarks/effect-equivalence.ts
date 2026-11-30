import { make } from "effect/Equivalence";

const sameBucket = make((left: number, right: number) => left % 10 === right % 10);
let matches = 0;
for (let value = 0; value < 20000; value++) {
    if (sameBucket(value, value + value % 21)) matches++;
}
console.log("comparisons=20000 matches=" + matches);
