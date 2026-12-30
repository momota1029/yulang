// The everyday case has only moving disks, with equal mass and no pegs.
function response(speed, gain) {
    if (!(speed > 0)) return [0, 0]
    return speed > 2 * gain ? [speed * 1.8, speed] : [speed, 0]
}

function wall(high, x, v, r, g) {
    if (x <= r) {
        const [kick, speed] = response(-v, -g)
        return [r, v + kick, speed, 0]
    }
    if (x >= high - r) {
        const [kick, speed] = response(v, g)
        return [high - r, v - kick, speed, high]
    }
    return [x, v, 0, 0]
}

const initial = Array.from({length: 40}, (_, i) =>
    [40 + 80 * (i % 9), 60 + 70 * Math.floor(i / 9), 12, 30 - 7 * (i % 9), 5 * i])

function simulate() {
    const step = 0.0166
    const gy = step * 400
    let disks = initial
    const impacts = []
    for (let round = 0; round < 20; ++round) {
        const moved = disks.map(([x,y,r,vx,vy]) => {
            vy += gy
            x += step * vx
            y += step * vy
            if (!Number.isFinite(x) || !Number.isFinite(y)) throw Error("position")
            return [x,y,r,vx,vy]
        })
        for (let i = 0; i < moved.length; ++i) {
            let [x,y,r,vx,vy] = moved[i]
            for (let j = i+1; j < moved.length; ++j) {
                const [h,k,r2,wx,wy] = moved[j]
                const dx=x-h, dy=y-k, q=dx*dx+dy*dy, size=r+r2
                if (q > size*size) continue
                const d = Math.sqrt(q)
                const speed = d ? 0 : Math.sqrt((vx-wx)**2+(vy-wy)**2)
                const nx = d ? dx/d : speed ? (wx-vx)/speed : 1
                const ny = d ? dy/d : speed ? (wy-vy)/speed : 0
                const [kick, hit] = response(-(vx-wx)*nx-(vy-wy)*ny,0)
                const half=kick*0.5, travel=(size-d)*0.5
                x += travel*nx
                y += travel*ny
                vx += half*nx
                vy += half*ny
                moved[j] = [h-travel*nx,k-travel*ny,r2,wx-half*nx,wy-half*ny]
                if (hit>0) impacts.push([i,j,x-r*nx,y-r*ny,hit])
            }
            const [a,u,sx,ex] = wall(800,x,vx,r,0)
            const [b,v,sy,ey] = wall(600,y,vy,r,gy)
            moved[i] = [a,b,r,u,v]
            if (sx>0) impacts.push([i,-1,ex,b,sx])
            if (sy>0) impacts.push([i,-1,a,ey,sy])
        }
        disks = moved
    }
    return [disks.reduce((s,b)=>s+b[0]+b[1],0),impacts.length]
}

for (let i=0; i<6; ++i) {
    const start = process.hrtime.bigint()
    const [total] = simulate()
    const dt = process.hrtime.bigint() - start
    console.log(total)
    console.log(String(dt))
}
