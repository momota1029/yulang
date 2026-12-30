"use strict";

// Explicit loops and handler state, as in rivals.py.
function run(name, n) {
    if (name === "right" || name === "wrap") {
        const xs = Array.from({length: n}, (_, i) => i + 1);
        let v = 7;
        for (let i = n - 1; i >= 0; i--) v = (xs[i] * 7 + v * 13) % 10007;
        return v;
    }
    if (name === "num") {
        let v = 1;
        for (let i = 1; i <= n; i++) v = i - v;
        return v;
    }
    if (name === "dots") {
        const xs = Array.from({length: n}, (_, i) => i * 1.0 - 0.25);
        let v = 0.25;
        for (const x of xs) v += x;
        return v;
    }
    let v = 3;
    if (name === "sum" || name === "reverse") {
        const xs = Array.from({length: n}, (_, i) => i * 7 + 1);
        if (name === "sum") {
            for (const x of xs) v += x;
        } else {
            for (const x of xs) v = (v * 31 + x) % 10007;
        }
        return v;
    }
    if (name === "partial") {
        for (let i = 0; i < n; i++) v += 3 * i;
        return v;
    }
    let s = 2;
    if (name === "multi") {
        for (let i = 0; i < n; i++) {
            const a = 3 * i + s++;
            const b = 2 * i + s++;
            v += a + b;
        }
    } else if (name === "branch") {
        for (let i = 0; i < n; i++) {
            v += i < 32 ? i : 3 * i + s++;
        }
    } else if (name === "cut") {
        for (let i = 0; i < n; i++) {
            if (3 * i > 75000) return 3 * i + s;
            v += 3 * i + s++;
        }
    } else {
        for (let i = 0; i < n; i++) v += 3 * i + s++;
    }
    return v + s;
}

const [name, reps] = process.argv.slice(2);
const n = ["rec", "right", "wrap"].includes(name) ? 1025 : 32771;
for (let i = 0; i < Number(reps); i++) {
    const start = process.hrtime.bigint();
    const answer = run(name, n);
    console.log(i, Number(process.hrtime.bigint() - start), answer);
}
