"use strict";
// This input is exact with JS numbers. No handler or VM setup is included.
function total(rows) {
    let s = 0;
    for (let i = 0; i < rows; i++) {
        let a = i, b = 5;
        for (let n = 64; n > 0; n--) {
            b += a;
            a += n;
        }
        s += b*2+1;
    }
    return s;
}

console.log(["rows", "answer", "median_ns", ...Array.from({length:9}, (_,i)=>i)].join("\t"));
for (const rows of [64, 512, 4096]) {
    const runs = [];
    let value;
    for (let i = 0; i < 13; i++) {
        const start = process.hrtime.bigint();
        value = total(rows);
        runs.push(Number(process.hrtime.bigint()-start));
        if (value !== rows*(174731+64*(rows-1))) throw Error("wrong answer");
    }
    const samples = runs.slice(4);
    console.log([rows, value, samples.slice().sort((a,b)=>a-b)[4], ...samples].join("\t"));
}
