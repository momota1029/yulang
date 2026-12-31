// Save just the old word needed by the consumer.
import { createInterface } from 'node:readline'

function read() {
    const xs = Array(6889).fill(-1)
    xs[0] = 0
    let s = 0
    for (let i = 0; i < 6889; ++i) {
        if (i === 512) break
        if (i < 5) xs[i] = i
        s += xs[i % 8]
    }
    return s
}

function snapshot() {
    const xs = Array(6889).fill(-1)
    xs[0] = 0
    let s = 0
    for (let i = 0; i < 6889; ++i) {
        if (i === 512) break
        const j = i % 5
        const k = i % 7
        const old = xs[k]
        xs[j] += 2
        s += xs[k] - old
    }
    return s + xs[0]
}

const cases = { read, snapshot }
let run
console.log('ready')
for await (const name of createInterface({ input: process.stdin })) {
    if (name === 'run') {
        const start = process.hrtime.bigint()
        const answer = String(run()) + '\n'
        const wall = process.hrtime.bigint() - start
        console.log(String(wall), answer.trim())
    } else if (name === 'end') {
        console.log('done')
    } else {
        run = cases[name]
        if (!run) throw new Error(name)
        console.log('case node')
    }
}
