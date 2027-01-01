"use strict";
const { readFileSync } = require("node:fs");

function loop(n) {
    let x = 7n;
    for (let i=0; i<n; i++) x = 3n*x+BigInt(i);
    return x;
}

function block(n) {
    let p = 3n, s = 0n, d = 1n, length = 1n;
    for (const bit of n.toString(2).slice(1)) {
        s = s+d*length+p*s;
        d = d+p*d;
        p *= p;
        length *= 2n;
        if (bit === "1") {
            p *= 3n;
            s = length+3n*s;
            d = 1n+3n*d;
            length += 1n;
        }
    }
    return s+p*7n;
}

console.log(["rows", "mode", "answer", "median_ns", ...Array.from({length:9}, (_,i)=>i)].join("\t"));
for (const n of [4096, 16384]) {
    const expected = BigInt(readFileSync(process.argv[2]+"/digits_plain"+n+".out", "utf8"));
    for (const run of [loop,block]) {
        const runs = [];
        let answer;
        for (let i = 0; i < 13; i++) {
            const start = process.hrtime.bigint();
            const value = run(n);
            answer = value % 1000003n;
            runs.push(Number(process.hrtime.bigint()-start));
            if (value !== expected) throw Error("wrong answer");
        }
        const samples = runs.slice(4);
        console.log([n, run.name, answer, samples.slice().sort((a,b)=>a-b)[4], ...samples].join("\t"));
    }
}
