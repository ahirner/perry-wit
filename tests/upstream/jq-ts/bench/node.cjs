const { bench } = require("./bench.js")
process.stdout.write(bench(process.argv[2], Number(process.argv[3])))
