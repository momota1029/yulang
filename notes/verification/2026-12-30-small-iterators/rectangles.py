"""Generate literal rows, their dynamic controls and independent integer answers."""
import json
import sys
from pathlib import Path


def cases(out):
    out.mkdir()
    for width in (2, 3, 5, 9, 17):
        names = [f"x{i}" for i in range(width)]
        value = " + ".join(f"{i+1}*{n}" for i,n in enumerate(names))
        for count in (1, 4, 11):
            rows = [[(j+1)**2 - 3*i for j in range(width)] for i in range(count)]
            rows[-1][-1] = 2**65 + 123
            for dynamic in (False,True):
                def cell(x):
                    return f"(a+({x}))" if dynamic else f"({x})"
                items = ",".join("("+",".join(map(cell,r))+")" for r in rows)
                code = f"""my series a =
    my $s = a
    for ({','.join(names)}) in [{items}]:
        &s += {value}
    $s
say: series 0
"""
                name = f"w{width}-n{count}-{'var' if dynamic else 'lit'}"
                expected = sum((j+1)*x for row in rows for j,x in enumerate(row))
                (out/(name+".yu")).write_text(code)
                (out/(name+".out")).write_text(str(expected)+"\n")


def check(src, tsv):
    rows = tsv.read_text().splitlines()[1:]
    assert len(rows) == 30
    for row in rows:
        key,*_,actual = row.split("\t")
        assert json.loads(actual) == (src/(key+".out")).read_text(), key


if __name__ == "__main__":
    directory = Path(sys.argv[1])
    if len(sys.argv) == 2:
        cases(directory)
    else:
        check(directory, Path(sys.argv[2]))
