"use strict";
function euclid(a, b) {
    while (b) {
        const r = a % b;
        a = b;
        b = r;
    }
    return a;
}

function pairs() {
    let total = 0;
    for (let i = 1; i <= 120; i++)
        for (let j = 1; j <= 120; j++)
            total += euclid(i, j);
    return total;
}

function vowels() {
    const b = Buffer.from("the quick brown fox jumps over the lazy dog ".repeat(200));
    let c = 0;
    for (let i = 0; i < b.length; i++) {
        const x = b[i];
        if (x === 97 || x === 101 || x === 105 || x === 111 || x === 117) c++;
    }
    return c;
}

function give() {
    let s = 0, state = 2;
    for (let i = 0; i < 4096; i++) {
        let x = i, n = i % 5;
        while (n) {
            x += n + state;
            state++;
            n--;
        }
        s += x;
    }
    return s + state;
}

for (const [name, f] of [["gcd", pairs], ["bytes", vowels], ["give", give]]) {
    for (let i = 0; i < 112; i++) {
        const start = process.hrtime.bigint();
        const value = f();
        const elapsed = process.hrtime.bigint() - start;
        console.log(name, i, Number(elapsed), value);
    }
}
