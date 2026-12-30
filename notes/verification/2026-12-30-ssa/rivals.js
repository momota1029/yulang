"use strict";

// Direct state updates for the two handlers and the tuple loop.
function mixed(n) {
    let acc = 0, state = 0;
    for (let i = 0; i < n; i++) {
        for (const v of [i + 1, i + 3]) {
            if (v < 1500) {
                acc += state + 1;
                state += v;
            } else {
                acc += state - 3;
                state -= v;
            }
        }
    }
    return acc + state;
}

function computed(n) {
    let s = 0;
    for (let i = 0; i < n; i++) {
        for (const [x, y] of [[i + 2, i * 3], [i * 2, n - i], [n, i + 1]]) {
            s += x < y ? x + y : x - y;
        }
    }
    return s;
}

function branch(n) {
    let s = 0;
    for (let i = 0; i < n; i++) {
        const v = 2 * i + 1;
        if (v < 1500) s += v;
        else s -= v;
    }
    return s;
}

const run = { mixed, computed, branch }[process.argv[2]];
const rows = [];
for (let trial = 0; trial < Number(process.argv[3] ?? 6); trial++) {
    const start = process.hrtime.bigint();
    const answer = run(65536);
    const elapsed = process.hrtime.bigint() - start;
    rows.push(`${elapsed} ${answer}`);
}
console.log(rows.join("\n"));
