"use strict";
const readline = require("node:readline");
const n = 200000;
const x = Float64Array.from({length: n+3}, (_, i) => 0.25*(i%1021) - 112);
const ids = Int32Array.from({length: n}, (_, i) => (131071*i) % n);
const op = Number(process.argv[2]);
const expected = process.argv.slice(3).map(Number);
const positions = [0, 1, 1020, n/2, n-1];
function read() {
    const p = new Float64Array(n);
    switch (op) {
    case 0:
        for (let i = 0; i < n; i++) p[i] = x[i+1] - x[i];
        break;
    case 1:
        for (let i = 0; i < n; i++) p[i] = x[i] - x[n-1-i];
        break;
    case 2:
        for (let i = 0; i < n; i++) p[i] = x[ids[i]];
        break;
    default:
        throw Error(op);
    }
    return p;
}
const lines = readline.createInterface({input: process.stdin});
console.log("ready");
lines.on("line", () => {
    const start = process.hrtime.bigint();
    const p = read();
    const ns = process.hrtime.bigint() - start;
    if (p.length !== n || positions.some((j, i) => p[j] !== expected[i]))
        throw Error("output mismatch");
    console.log(String(ns));
});
