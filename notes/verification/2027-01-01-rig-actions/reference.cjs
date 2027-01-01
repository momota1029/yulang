"use strict";
const {readFileSync} = require("node:fs");

function loop(n) {
    let a=false, b=false, c=false, d=false, e=false, f=false, g=false, h=true;
    for (let i=0; i<n; i++) {
        const nextA = h || f, nextC = b || h;
        h = g; g = f; f = e; e = d; d = c; c = nextC; b = a; a = nextA;
    }
    return a + 2*b + 4*c + 8*d + 16*e + 32*f + 64*g + 128*h;
}

function block(n) {
    let x = 128, rows = [160,1,130,4,8,16,32,64], square = new Array(8);
    while (n) {
        if (n & 1) {
            let next = 0;
            for (let i=0; i<8; i++) if (x & rows[i]) next |= 1 << i;
            x = next;
        }
        n >>= 1;
        if (n) {
            for (let i=0; i<8; i++) {
                let paths = 0;
                for (let m=rows[i]; m; m &= m-1) paths |= rows[31-Math.clz32(m & -m)];
                square[i] = paths;
            }
            const tmp = square; square = rows; rows = tmp;
        }
    }
    return x;
}

console.log(["rows","mode","answer","median_ns",...Array.from({length:9},(_,i)=>i)].join("\t"));
for (const n of [4097,65536]) {
    const expected = Number(readFileSync(process.argv[2]+"/cycle8_"+n+".out","utf8"));
    for (const run of [loop,block]) {
        const times = [];
        let value;
        for (let i=0; i<41; i++) {
            const start = process.hrtime.bigint();
            value = run(n);
            times.push(Number(process.hrtime.bigint()-start));
            if (value !== expected) throw Error("unexpected set");
        }
        const samples = times.slice(32);
        console.log([n,run.name,value,samples.slice().sort((a,b)=>a-b)[4],...samples].join("\t"));
    }
}
