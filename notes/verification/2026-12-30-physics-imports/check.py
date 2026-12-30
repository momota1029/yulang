"""Check every disk and impact after each step, including both peg orders."""
from pathlib import Path
import hashlib
import os
import random
import subprocess
import sys

def examples():
    yield [], 0.0
    yield [], 0.25
    yield [(1,40,40,5,0,0)], 0.01
    yield [(1,16,16,5,0,0)]*4, 0.01
    yield [(0,16,16,5,1,-2)]*4, 0.01
    yield [(0,1,1,6,-9,-10),(0,147,119,9,2,3)], 0.02
    peg=(1,75,60,12,0,0)
    left=(0,55,60,10,3,0)
    right=(0,95,60,10,-3,0)
    for disks in ([peg,left,right],[left,peg,right],[right,left,peg],[left,peg,right,peg],
                  [peg,right,left,peg,left,right], [right,peg,left,right,peg,left]):
        yield disks, 0.125
    rng=random.Random(223)
    for i in range(36):
        def disk():
            peg=rng.randrange(6)<i%5
            x,y=(75,60) if i%7==0 else (rng.randrange(-4,156),rng.randrange(-4,125))
            vx,vy=(0,0) if peg else (rng.randrange(-29,30),rng.randrange(-29,30))
            return int(peg),x,y,rng.randrange(1,18),vx,vy
        yield [disk() for _ in range(3+i%19)], [0.0,0.002,0.0166,0.25,1.0][i%5]

def text(disks,dt):
    def disk(d):
        fixed,x,y,r,vx,vy=d
        if fixed:
            return f"peg(pt ({x}) ({y}),{r})"
        return f"ball(pt ({x}) ({y}),{r},pt ({vx}) ({vy}))"
    return f"simulate_case [{','.join(map(disk,disks))}] {dt}"

head = r"""use std::physics::*
use std::mark::drawing::{pt}
my arena0 = arena(pt 0 0, pt 150 120, pt (-15) 45, 0.8)
my show_motion (m:motion) =
    say: m.bodies.map: \b -> (b.center.x,b.center.y,b.velocity.x,b.velocity.y,b.radius,b.fixed)
    say: m.impacts.map: \h -> (h.a,h.b,h.position.x,h.position.y,h.speed)
my simulate_case (xs:list body) dt =
    my $bs=xs
    for i in 0..<7:
        my m = advance arena0 dt $bs
        show_motion m
        &bs = m.bodies
    show_motion (advance_steps arena0 dt 7 xs)
"""

def main(out,before,*others):
    out.mkdir()
    env=dict(os.environ,YUAMI_CACHE="off",YULANG_CACHE="off")
    cases=list(examples())
    print("group cases states impacts sha256")
    for start in range(0,len(cases),8):
        group=cases[start:start+8]
        program=out/f"order-{start}.yu"
        program.write_text(head+"\n".join(text(*row) for row in group)+"\n")
        def run(exe):
            p=subprocess.run([exe,"run","--depth","65536",program],stdout=subprocess.PIPE,
                             env=env,timeout=180,check=True)
            return p.stdout
        answer=run(before)
        for exe in others:
            assert run(exe)==answer,(start,exe)
        rows=answer.splitlines()
        assert len(rows)==len(group)*16
        total=hits=0
        for j,(items,dt) in enumerate(group):
            lines=rows[j*16:j*16+16]
            assert all(r.count(b"(")==len(items) for r in lines[::2])
            total+=7*len(items)
            assert lines[-2]==lines[-4]
            parts=[r[1:-1] for r in lines[1:-2:2] if r!=b"[]"]
            assert lines[-1]==b"["+b", ".join(parts)+b"]"
            hits+=lines[-1].count(b"(")
        print(start,len(group),total,hits,hashlib.sha256(answer).hexdigest(),flush=True)

if __name__=="__main__":
    main(*(Path(p).absolute() for p in sys.argv[1:]))
