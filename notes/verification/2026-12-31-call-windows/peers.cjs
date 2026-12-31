"use strict";
const assert = require("node:assert/strict");

function bank() {
    const rows = Array.from({ length: 100 }, (_, id) => ({ id, balance: 1000, count: 0 }));
    for (let k = 0; k < 5000; k++) {
        const i = 37*k % 100, j = (61*k+1) % 100, m = k % 50;
        const p = rows[i], q = rows[j];
        if (p.balance >= m && i !== j) {
            rows[i] = { id: i, balance: p.balance-m, count: p.count+1 };
            rows[j] = { id: j, balance: q.balance+m, count: q.count+1 };
        }
    }
    return rows.reduce((s, x) => s+x.id*x.balance+x.count, 0);
}

function insert(t, k) {
    if (!t) return [null, k, null];
    const [left, v, right] = t;
    if (k < v) return [insert(left, k), v, right];
    if (k > v) return [left, v, insert(right, k)];
    return t;
}

function walk(t, h) {
    return t ? walk(t[2], (walk(t[0],h)*31+t[1]) % 1000003) : h;
}

function bst() {
    let t = null;
    for (let i = 0; i < 2000; i++) t = insert(t, i*7919 % 10007);
    return walk(t, 7);
}

function add(xs, i) {
    xs.push(i);
    return xs;
}

function helper() {
    let xs = [];
    for (let i = 0; i < 4096; i++) {
        xs = add(xs, i);
        xs.push(i+1);
    }
    return xs.length + xs[0] + xs[1] + xs[8190] + xs[8191];
}

for (const [f, expected] of [[helper, 16384], [bst, 15524], [bank, 5170300]]) {
    for (let i = 0; i < 112; i++) {
        const start = process.hrtime.bigint();
        const value = f();
        const elapsed = process.hrtime.bigint() - start;
        assert.equal(value, expected);
        console.log(["Node", f.name, process.argv[2], i, elapsed].join(","));
    }
}
