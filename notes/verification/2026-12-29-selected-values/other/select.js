"use strict";
const readline = require("node:readline");
const x = Float64Array.from({length: 200000},
    (_, i) => 0.25 * ((7919 * i) % 16381) - 1024.0);
function loop() {
    const p = new Float64Array(x.length);
    let n = 0;
    for (let i = 0; i < x.length; i++) {
        const v = x[i];
        if (v > 750) p[n++] = v;
    }
    return p.subarray(0, n);
}
const select = process.argv[2] === "loop" ? loop : () => x.filter(v => v > 750);
const lines = readline.createInterface({input: process.stdin});
console.log("ready");
lines.on("line", () => {
    const start = process.hrtime.bigint();
    const p = select();
    const ns = process.hrtime.bigint() - start;
    if (p.length !== 113350 || p[0] !== 955.75 || p[1] !== 2935.5 || p[2] !== 820 ||
        p[p.length >> 1] !== 1400.5 || p[p.length - 1] !== 1845.25) {
        throw Error("wrong values");
    }
    console.log(ns.toString());
});
