"use strict";
const readline = require("node:readline");
const fs = require("node:fs");
const read = file => fs.readFileSync(file, "utf8").trim().split("\n").map(Number);
const x = Float64Array.from(read(process.argv[2]));
const expected = Int32Array.from(read(process.argv[3]));
if (x.length !== 65536 || expected.length !== x.length) throw new Error("length");
const byValue = (a, b) => x[a] - x[b];
console.log("ready");
readline.createInterface({input: process.stdin}).on("line", () => {
    const start = process.hrtime.bigint();
    const ids = new Int32Array(x.length);
    for (let i = 0; i < x.length; ++i) ids[i] = i;
    ids.sort(byValue);
    const ns = process.hrtime.bigint() - start;
    for (let i = 0; i < x.length; ++i)
        if (ids[i] !== expected[i]) throw new Error("order");
    console.log(ns.toString());
});
