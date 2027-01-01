function run(count) {
    let total = 0;
    for (let i = 0; i < 256; ++i) {
        let a = i, b = 5;
        for (let n = count; n > 0; --n) {
            b += a;
            a += n;
        }
        total += b;
    }
    return total;
}

for (const n of [64, 4096]) {
    for (let k = -16; k < 31; ++k) {
        const start = process.hrtime.bigint();
        const value = run(n);
        const elapsed = process.hrtime.bigint() - start;
        console.log(n, k, Number(elapsed), value);
    }
}
