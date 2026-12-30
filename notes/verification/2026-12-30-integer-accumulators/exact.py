"""Compare complete decimal outputs separately from the timed length check."""
import math
import subprocess
import sys
import os
from pathlib import Path

out = Path(sys.argv[1])
out.mkdir()
ref = []
program = [r"""my fact n = (1..n).fold 1 \s k -> s*k
my pair n = (0..<n).fold (0,1) \(a,b) _ -> (b,a+b)
my reverse n = (0..<n).fold (7,-5) \(a,b) _ -> (b-a,a)
my three n = (0..<n).fold (-3,5,7) \(a,b,c) _ -> (b,c,a-c)"""]
for n in [0, 1, 20, 63, 64, 65, 128, 499, 500, 999]:
    ref.append(str(math.factorial(n)))
    program.append(f"say: fact {n}")
for n in [1, 63, 64, 65, 92, 93, 94, 512, 1540, 4095, 5000, 10001]:
    a, b = 0, 1
    x, y = 7, -5
    p, q, r = -3, 5, 7
    for i in range(n):
        a, b = b, a + b
        x, y = y - x, x
        p, q, r = q, r, p - r
    for k, (name, values) in enumerate([("pair", (a, b)), ("reverse", (x, y)), ("three", (p, q, r))]):
        names = [f"field_{n}_{k}_{i}" for i in range(len(values))]
        program.append(f"my ({','.join(names)}) = {name} {n}")
        program.extend("say: " + part for part in names)
        ref.extend(map(str, values))
source = out / "full.yu"
source.write_text("\n".join(program) + "\n")
expected = ("\n".join(ref) + "\n").encode()
(out / "full.out").write_bytes(expected)
for binary in sys.argv[2:]:
    result = subprocess.check_output([binary, "run", "--depth", "65536", source],
        env=dict(os.environ, YUAMI_CACHE="off", YULANG_CACHE="off"))
    assert result == expected, binary
print(len(ref), len(expected), len(sys.argv) - 2)
