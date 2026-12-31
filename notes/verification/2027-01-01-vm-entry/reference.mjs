// Accumulators stay exactly representable as Number on the entire input set.
import { createInterface } from "node:readline";
import { hrtime } from "node:process";

function compute(n) {
    let total = 0;
    for (let j = 1; j <= 512; ++j) {
        let t = 7;
        for (let i = j; i < j + n; ++i) t += i * 2 + 1;
        total += t;
    }
    return total;
}

for await (const line of createInterface({input: process.stdin})) {
    const n = Number(line);
    const start = hrtime.bigint();
    const result = compute(n);
    const elapsed = hrtime.bigint() - start;
    console.log(elapsed.toString(), result);
}
