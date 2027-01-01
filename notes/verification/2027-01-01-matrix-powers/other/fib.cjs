function loop(n) {
    let a = 0n, b = 1n;
    for (let i = 0; i < n; ++i) {
        const next = a + b;
        a = b;
        b = next;
    }
    return a;
}

function doubling(n) {
    let a = 0n, b = 1n;
    for (const bit of n.toString(2)) {
        const c = a * (2n*b - a), d = a*a + b*b;
        a = bit === "0" ? c : d;
        b = bit === "0" ? d : c + d;
    }
    return a;
}

const [warm, runs] = process.argv.slice(2).map(Number);
for (const f of [loop, doubling]) {
    for (const n of [1024, 4096, 16384, 1_000_000]) {
        if (f === loop && n === 1_000_000) continue;
        for (let k = -warm; k < runs; ++k) {
            const start = process.hrtime.bigint();
            const value = f(n);
            const elapsed = process.hrtime.bigint() - start;
            console.log(f.name, n, k, Number(elapsed), value.toString(16));
        }
    }
}
