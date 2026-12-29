"use strict";
const readline = require("node:readline");
const n = 200000;
const x = Float64Array.from({length: n}, (_, i) => 0.25*(i%1021) - 112);
const op = Number(process.argv[2]);
const expected = Number(process.argv[3]);

function sum() {
    let s = op === 0 ? 0 : 17;
    if (op === 0) {
        for (let i = 0; i < n; i++) s += x[i] > 0;
    } else if (op === 1) {
        for (let i = 0; i < n; i++) if (x[i] > 0) s += i;
    } else {
        for (let i = 0; i < n; i++) if (x[i] > 0) s += x[i];
    }
    return s;
}
console.log("ready");
readline.createInterface({input: process.stdin}).on("line", () => {
    const start = process.hrtime.bigint();
    const result = sum();
    const elapsed = process.hrtime.bigint() - start;
    if (result !== expected) throw new Error("wrong result");
    console.log(elapsed.toString());
});
