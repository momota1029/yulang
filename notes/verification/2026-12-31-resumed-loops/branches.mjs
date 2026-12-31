// The first branch gets a copy. Transfer the original to the final branch.
import { createInterface } from 'node:readline'

function branch(first, second) {
    function run(xs, start, n) {
        for (let i = start; i < 2048; ++i) {
            xs[0] += 1
            const middle = xs[0]
            xs[0] += 2
            if (i === first || i === second) {
                return run(xs.slice(), i+1, n+middle+10) + run(xs, i+1, n+middle+20)
            }
        }
        return xs[0]+n
    }
    return () => run(Array(1024).fill(0), 0, 0)
}

const cases = {
    twice0: branch(0, -1), twice2: branch(2, -1), twice2000: branch(2000, -1),
    split3: branch(2, 3), split1024: branch(2, 1024)
}
