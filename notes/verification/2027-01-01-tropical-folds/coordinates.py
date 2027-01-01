"""Check each coordinate separately, including ties and missing edges."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir()
for width in range(2, 9):
    labels = "abcdefgh"[:width]
    names = ",".join(labels)
    for mode in (min, max):
        for sign in (-1, 1):
            for n in (64, 129):
                state = tuple(sign*11*(j-1) for j in range(width))
                initial = ",".join(str(x) for x in state)
                weights = [sign*(j-3) for j in range(width)]
                start = -32
                for i in range(start, start+n):
                    state = tuple(mode(x+weights[j], state[(j+1)%width] if j else i)
                                  for j,x in enumerate(state))
                row = []
                for j,v in enumerate(labels):
                    x = f"{v}{weights[j]:+d}"
                    y = labels[(j+1)%width] if j else "i"
                    cmp = "<" if (mode is min) == (j%2 == 0) else ">"
                    a,b = (x,y) if j%2 == 0 else (y,x)
                    row.append(f"if {x} {cmp} {y}: {a} else: {b}")
                body = ",".join(row)
                source = rf"my ({names}) = (({start})..<{start+n}).fold ({initial}) \({names}) i -> ({body})"
                source += "\n" + "".join(f"say: {name}\n" for name in labels)
                path = out / f"{mode.__name__}_{width}_{sign}_{n}"
                path.with_suffix(".yu").write_text(source)
                path.with_suffix(".out").write_text("".join(f"{v}\n" for v in state))
