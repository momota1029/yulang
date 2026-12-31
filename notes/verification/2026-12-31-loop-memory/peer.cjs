'use strict';

// Keep each visited location in the same growing queue as the Yuami code.
function bfs(w) {
    const dist = new Array(w*w).fill(-1);
    dist[0] = 0;
    const queue = [0];
    let head = 0, sum = 0;
    const moves = [[1,0],[-1,0],[0,1],[0,-1]];
    while (head < queue.length) {
        const c = queue[head++], d = dist[c];
        sum += d;
        const x = c % w, y = Math.floor(c / w);
        for (const [dx,dy] of moves) {
            const a = x+dx, b = y+dy;
            if (a >= 0 && a < w && b >= 0 && b < w) {
                const t = b*w+a;
                if (dist[t] < 0 && !(t*7919 % 10 < 3 && t > 0)) {
                    dist[t] = d+1;
                    queue.push(t);
                }
            }
        }
    }
    return sum;
}

for (let i=0; i<112; ++i) {
    const start = process.hrtime.bigint();
    const answer = bfs(80);
    const ns = process.hrtime.bigint() - start;
    if (answer !== 24360) throw new Error(String(answer));
    console.log(answer);
    console.log(String(ns));
}
