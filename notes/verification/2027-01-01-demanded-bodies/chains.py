"""Body visits for discovered, repeated and already published dependencies."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir(exist_ok=True)
for n in (1, 4, 16, 32, 48):
    pre = ["our choose b x y = if b: x else: y", "pub role Test 's:"]
    methods = [f"    pub s.pick{i} x b = choose b s x" for i in range(n)]
    uses = [f"say: ({i}).pick{i} 0 true" for i in range(n)]
    text = "\n".join([*pre, *methods, "impl Test 's", *uses, ""])
    (out / f"universal{n:03}.yu").write_text(text)
    for name, body in [
        ("chain", "x.m{k}"),
        ("twice", "x.m{k}+x.m{k}"),
        ("field", "x.v+x.m{k}"),
    ]:
        # Two calls per body also double the subsequent code expansion.
        if name == "twice" and n > 16:
            continue
        methods = [f"    our x.m{i} = " + body.format(k=i+1) for i in range(n)]
        methods.append(f"    our x.m{n} = x.v")
        source = "\n".join(["struct box {v:int} with:", *methods, "say: (box {v:0}).m0", ""])
        (out / f"{name}{n:03}.yu").write_text(source)
