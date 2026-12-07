// node:path: POSIX joining, normalization and parsing.

import path from "node:path";

console.log("path", path.join("/a/b", "../c", "./d"), path.dirname("/a/b/c/"),
  path.normalize("a//b/../c/"), path.basename("/x/y.ts", ".ts"), path.extname("a.b.c"),
  JSON.stringify(path.parse("/home/u/f.txt")), path.format({ dir: "/d", name: "n", ext: ".e" }),
  path.isAbsolute("./x"), path.sep);
