"use strict";
const {readFileSync} = require("node:fs");

function loop(n) {
    let a=true, b=false, c=true, d=true, e=false, f=false, g=false, h=false;
    for (let i=0; i<n; i++) {
        const na=h!==(a||b), nb=a!==(b||c), nc=b!==(c||d), nd=c!==(d||e);
        const ne=d!==(e||f), nf=e!==(f||g), ng=f!==(g||h), nh=g!==(h||a);
        a=na; b=nb; c=nc; d=nd; e=ne; f=nf; g=ng; h=nh;
    }
    return a + 2*b + 4*c + 8*d + 16*e + 32*f + 64*g + 128*h;
}

function packed(n) {
    let x = 13;
    for (let i=0; i<n; i++) x = ((x<<1 | x>>7) ^ (x | x>>1 | x<<7)) & 255;
    return x;
}

function cycle(n) {
    let x = 13;
    const seen = new Int16Array(256).fill(-1), history = new Uint8Array(256);
    for (let i=0; i<n; i++) {
        const j = seen[x];
        if (j >= 0) return history[j + (n-i) % (i-j)];
        seen[x] = i;
        history[i] = x;
        x = ((x<<1 | x>>7) ^ (x | x>>1 | x<<7)) & 255;
    }
    return x;
}

console.log(["rows","mode","answer","median_ns",...Array.from({length:9},(_,i)=>i)].join("\t"));
for (const n of [4097,65536]) {
    const expected = Number(readFileSync(process.argv[2]+"/ring"+n+".out","utf8"));
    for (const run of [loop,packed,cycle]) {
        const times = [];
        let value;
        for (let i=0; i<41; i++) {
            const start = process.hrtime.bigint();
            value = run(n);
            times.push(Number(process.hrtime.bigint()-start));
            if (value !== expected) throw Error("wrong ring");
        }
        const samples = times.slice(32);
        console.log([n,run.name,value,samples.slice().sort((a,b)=>a-b)[4],...samples].join("\t"));
    }
}
