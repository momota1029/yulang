"use strict";

function bank() {
    const xs = Array.from({length: 100}, (_, id) => ({id, balance: 1000, count: 0}));
    for (let k = 0; k < 5000; k++) {
        const i = k*37 % 100, j = (k*61+1) % 100, m = k % 50;
        const p = xs[i], q = xs[j];
        if (p.balance > m-1 && i !== j) {
            xs[i] = {id: i, balance: p.balance-m, count: p.count+1};
            xs[j] = {id: j, balance: q.balance+m, count: q.count+1};
        }
    }
    return xs.reduce((v, x) => v + x.id*x.balance + x.count, 0);
}

function log() {
    const text = Array.from({length: 1500}, (_, i) =>
        "2026-12-30 level=" + (i%7 ? "INFO" : "ERROR") +
        " ms=" + (i*37 % 500) + " path=/a/b").join("\n");
    let v = 0;
    for (const row of text.split("\n")) {
        const p = row.split(" ");
        if (p[1] === "level=ERROR") v += Number(p[2].split("=")[1]);
    }
    return v;
}

const test = process.argv[2] === "bank" ? bank : log;
for (let i = 0; i < 48; i++) {
    const start = process.hrtime.bigint();
    const answer = test();
    console.log(Number(process.hrtime.bigint()-start), answer);
}
