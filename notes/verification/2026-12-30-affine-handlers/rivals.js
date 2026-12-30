"use strict";

function first(n) {
    let s = 7;
    for (let i = 0; i < n; i++) {
        const v = i + 1;
        if (v < 32769) s += v;
        else return 3 * s + v;
    }
    return s;
}

function reply(n) {
    let s = 3, acc = 11;
    for (let i = 10; i < n + 10; i++) {
        for (const v of [i * 2 - 20, i * 2 - 19]) {
            let delta;
            if (v === 65535) return s * 2 + v + 100;
            if (v < 120) {
                delta = s + 1;
                s += v;
            } else {
                delta = v;
                s -= 1;
            }
            acc += delta;
        }
    }
    return acc + s + 100;
}

function skip(n) {
    let s = 0;
    for (let i = 0; i < n; i++) {
        if (i % 3 === 1) continue;
        const v = i + 1;
        if (v < 57) s += v;
        else if (v > 49152) return s - v;
        else s += 2 * v;
    }
    return s;
}

const run = { first, reply, skip }[process.argv[2]];
const rows = [];
for (let trial = 0; trial < 72; trial++) {
    const start = process.hrtime.bigint();
    const answer = run(65536);
    const ns = process.hrtime.bigint() - start;
    rows.push([ns, answer].join(" "));
}
console.log(rows.join("\n"));
