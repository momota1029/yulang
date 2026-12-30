"use strict";

function stop(j) {
    let s = 7*j;
    const offset = j % 32;
    for (let i = 0; i < 64; i++) {
        const v = i + offset;
        if (v >= 31) return s + v;
        s += v;
    }
    return s;
}

function reply(j) {
    let s = 7*j, a = j;
    for (let i = 0; i < 64; i++) {
        const v = i + j;
        if (v < 500) {
            a += s + 1;
            s += v;
        } else {
            a += s - 3;
            s -= v;
        }
    }
    return a + s;
}

function product(j) {
    let s = j;
    for (let i = 0; i < 64; i++) {
        for (const [x, y] of [[i+2, i*3], [i*2, 64-i], [64, i+1]]) {
            s += x < y ? x+y : x-y;
        }
    }
    return s;
}

const f = { stop, reply, product }[process.argv[2]];
function many() {
    let total = 0;
    for (let j = 0; j < 1024; j++) total += f(j);
    return total;
}

const rows = [];
for (let trial = 0; trial < Number(process.argv[3]); trial++) {
    const start = process.hrtime.bigint();
    const answer = many();
    const ns = process.hrtime.bigint() - start;
    rows.push([ns, answer].join(" "));
}
console.log(rows.join("\n"));
