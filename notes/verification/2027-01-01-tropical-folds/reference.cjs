"use strict";
const { readFileSync } = require("node:fs");

function loop(n) {
    let a = 0, b = 5;
    for (let i=0; i<n; i++) {
        const y = Math.min(a+3, b+1);
        b = Math.min(a+2, b+4);
        a = y;
    }
    return a+97*b;
}

function block(n) {
    let a = 0, b = 5;
    let p = 3, q = 1, r = 2, s = 4;
    while (n) {
        if (n % 2) {
            const y = Math.min(p+a, q+b);
            b = Math.min(r+a, s+b);
            a = y;
        }
        n >>= 1;
        if (n) {
            const u = Math.min(p+p, q+r), v = Math.min(p+q, q+s);
            const w = Math.min(r+p, s+r), z = Math.min(r+q, s+s);
            p = u; q = v; r = w; s = z;
        }
    }
    return a+97*b;
}

console.log(["rows", "mode", "answer", "median_ns", ...Array.from({length:9}, (_,i)=>i)].join("\t"));
for (const n of [4096, 65536]) {
    const expected = Number(readFileSync(process.argv[2]+"/paths"+n+".out", "utf8"));
    for (const run of [loop,block]) {
        const runs = [];
        let answer;
        for (let i = 0; i < 13; i++) {
            const start = process.hrtime.bigint();
            const value = run(n);
            answer = value;
            runs.push(Number(process.hrtime.bigint()-start));
            if (value !== expected) throw Error("wrong answer");
        }
        const samples = runs.slice(4);
        console.log([n, run.name, answer, samples.slice().sort((a,b)=>a-b)[4], ...samples].join("\t"));
    }
}
