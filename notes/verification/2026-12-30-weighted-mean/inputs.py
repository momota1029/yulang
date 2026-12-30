"""Deterministic boundary cases for the whole adjusted history."""
import math
from pathlib import Path
import random
import sys

def generate():
    top = float.fromhex('0x1.fffffffffffffp+1023')
    sub = float.fromhex('0x1p-1074')
    tiny = float.fromhex('0x1p-1022')
    edge = [0.,-0.,sub,-sub,tiny,-tiny,top,-top,0.5*top,-0.5*top,1.,-1.,0.5]
    yield []
    yield [-0.]
    yield [0.,-0.,-0.,0.]
    yield [1., 5.]
    yield [1., 1., 1., 1., 1.]
    yield [top,-top]*19
    yield [top, -0.75*top, top, -top, sub, 4., 0., sub]
    yield [top, math.nextafter(top,0.), top, top]
    yield [sub,-sub,0.,sub,tiny,tiny,-tiny,tiny,sub]
    yield [1e16,1.,-1e16,3.,1e-12]
    yield edge
    rng = random.Random(217)
    yield [rng.choice(edge) for _ in range(127)]
    yield [math.ldexp(rng.uniform(-1.,1.),rng.randrange(-1073,1024)) for _ in range(256)]
    yield [rng.randint(-100,100)*0.125 for _ in range(521)]

def write(root):
    root.mkdir()
    cases=list(generate())
    for i,alpha in enumerate([1.,0.9999999999999999,0.75,0.5,0.2,0.1,1e-11,1e-20,5e-324]):
        lines = ["use std::stats::sliding::ewm_mean"]
        for j,xs in enumerate(cases):
            lines.append(f"my x{j}: list float = {xs}")
            lines.append(f"say: ewm_mean {alpha} x{j}")
        (root/f"sample-{i}.yu").write_text("\n".join(lines)+"\n")
    print(len(cases)*9,sum(map(len,cases))*9)

if __name__=="__main__":
    write(Path(sys.argv[1]))
