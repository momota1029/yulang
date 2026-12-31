import { createInterface } from 'node:readline'

function every(period) {
    function ask() { return 10 }
    return function run() {
        const xs = Array(1024).fill(0)
        let n = 0
        for (let i = 0; i < 2048; ++i) {
            xs[0] += 1
            const middle = xs[0]
            xs[0] += 2
            if (i % period === 0) n += ask() + middle
        }
        return xs[0]+n
    }
}

function intStateSaved() {
    let s = 0
    function ask(i) {
        s += 1
        return i+10
    }
    const xs = Array(1024).fill(0)
    let n = 0
    for (let i = 0; i < 2048; ++i) {
        xs[0] += 1
        const middle = xs[0]
        xs[0] += 2
        n += ask(i) + middle
    }
    return xs[0]+n+s
}

function double() {
    let s = 0
    function ask() { return s++ }
    let n = 0
    for (let i = 0; i < 2048; ++i) {
        n += ask()
        n += ask()
    }
    return n+s
}

const cases = { every1: every(1), every2: every(2), every64: every(64), intStateSaved, double }
