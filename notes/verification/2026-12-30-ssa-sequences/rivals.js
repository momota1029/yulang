"use strict";

// Explicit loops replace tail calls and the handler, just as in rivals.py.
function run(name, n) {
    if (["arr", "dependent", "through", "loop_list", "hoisted", "via_partial"].includes(name)) {
        const xs = name === "arr" ? [7, 33, 11, 26, 5, 18, 1, 8]
            : Array.from({length: 64}, (_, i) => i * 17 + 3);
        const ys = ["arr", "dependent"].includes(name) ? null
            : Array.from({length: n}, (_, i) => i * 3);
        let s = 3;
        if (["hoisted", "via_partial"].includes(name)) {
            const k = 51, f = x => x < k ? x + 1 : x - k;
            for (const i of ys) s = f(xs[(s + i) % xs.length]);
        } else if (ys) {
            for (const i of ys) s = xs[(s + i) % xs.length];
        } else {
            for (let i = 0; i < n; i++) s = xs[(s + i) % xs.length];
        }
        return s;
    }
    if (name === "length") {
        const xs = Array.from({length: n}, (_, i) => i * 3);
        let s = 17, i = 0;
        while (i < xs.length) s += xs[i++];
        return s;
    }
    if (name === "pair_tail") {
        const xs = Array.from({length: 64}, (_, i) => i * 17 + 3);
        let a = 0, b = 7;
        while (n) {
            const next = a + xs[(b + n) % 64];
            a = b;
            b = next;
            n--;
        }
        return b;
    }
    let s = 0;
    if (name === "tally") {
        const k = 41, f = i => i < k ? i * 7 : i - k;
        for (let i = 0; i < n; i++) s += f(i);
        return s;
    }
    if (name === "real") {
        const xs = Array.from({length: 64}, (_, i) => i + 0.25);
        const times = x => x * 2.0;
        for (let i = 0; i < n; i++) s += times(xs[i * 7 % 64]);
        return s;
    }
    if (name === "bits") {
        const xs = Array.from({length: 64}, (_, i) => i < 23);
        for (let i = 0; i < n; i++) s += xs[(s + i) % 64] ? 1 : 2;
        return s;
    }
    const xs = Array.from({length: 64}, (_, i) => i * 3);
    if (name === "back") {
        while (n) s += xs[n-- * 7 % 64];
    } else if (name === "outer") {
        const h = (a, b) => a * 3 + b;
        for (let i = 0; i < n; i++) s += h(i, xs[i % 64]);
    } else if (name === "nestdep") {
        for (let i = 0; i < n; i++) {
            let t = 0;
            for (let j = 0; j < 10; j++) t += xs[(i * j + t) % 64];
            s += t;
        }
    } else if (name === "send") {
        let state = 1;
        for (let i = 0; i < n; i++) {
            const v = xs[i % 64] * 5;
            if (v < 500) {
                s += state + 1;
                state += v;
            } else {
                s += state - 3;
                state -= v;
            }
        }
        return s + state;
    } else throw new Error(name);
    return s;
}

for (let i = 0; i < Number(process.argv[3]); i++) {
    const start = process.hrtime.bigint();
    const answer = run(process.argv[2], 32771);
    console.log(i, Number(process.hrtime.bigint() - start), answer);
}
