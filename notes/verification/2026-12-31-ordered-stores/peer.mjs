// Save just the old word needed by the consumer.
import { createInterface } from 'node:readline'

function paired() {
    const xs = Array(6889).fill(-1)
    xs[0] = 0
    let s = 0
    for (let i = 0; i < 6889; ++i) {
        if (i === 16) break
        xs[i] = i
        xs[i+1] = xs[i]+2
        s += xs[i+1]
    }
    return s + xs[0]
}

function overlap() {
    const xs = Array(6889).fill(-1)
    xs[0] = 0
    let s = 0
    for (let i = 0; i < 4096; ++i) {
        const j = i % 5
        const k = i % 7
        const before = xs[k]
        xs[j] += 2
        const middle = xs[j]
        xs[k] = xs[j] + 1
        s += xs[j] - middle + xs[k] - before
    }
    return s + xs[0]
}

function dual() {
    const xs = Array(6889).fill(-1)
    xs[0] = 0
    const ys = xs.slice()
    let s = 0
    for (let i = 0; i < 4096; ++i) {
        const j = i % 127
        const x = xs[j]
        xs[j] = ys[j]+1
        ys[j] = x+2
        s += xs[j]-ys[j]
    }
    return s + xs[0] + ys[0]
}

function four() {
    const xs = Array(6889).fill(-1)
    xs[0] = 0
    let s = 0
    for (let i = 0; i < 4096; ++i) {
        xs[i] = i
        xs[i+1] = xs[i]+2
        xs[i+2] = xs[i+1]+3
        xs[i+3] = xs[i+2]+4
        s += xs[i+3]
    }
    return s + xs[0]
}

const cases = { paired, overlap, dual, four }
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
