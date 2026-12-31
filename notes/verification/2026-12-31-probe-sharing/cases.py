"""Generate additional checks and extend the resident worker in a scratch directory."""
from itertools import product
from pathlib import Path
import shutil
import sys

target = Path(sys.argv[1])
source = Path("notes/verification/2026-12-31-propagation")
folder = target / "cases"
folder.mkdir(exist_ok=True)


def strings(n):
    code = 'our batch flag =\n    my x0 = "a"\n'
    code += "".join(f'    my x{i} = if flag: x{i-1} else: "b"\n' for i in range(1, n+1))
    return code + "    [" + ",".join(f"x{i}.len" for i in range(1, n+1)) + "]\nsay: batch true\n"


def paired(n):
    return ('pub f (s:str) = (s' + '.trim'*n + ', s' + '.trim'*n +
            '.len)\nsay: f "  test  "\n')


def defaults(n):
    code = 'our add {offset=1} x = x + offset\nour batch a =\n'
    return code + "    [" + ",".join(
        "add(a)" if i % 2 == 0 else f"add {{offset:{i},}} a" for i in range(n)
    ) + "]\nsay: batch 3\n"


for i, (arg, alt, expr) in enumerate(product(
    ['2', 'true', '"text"', '1.5', '[1]', '(1,2)', '{x:1,}'],
    ['0', '"ok"', 'false', '[]'],
    ['x', 'x+1', 'x.len', 'x.0', 'x.x', 'x/2', 'x < 2', 'x.show'],
)):
    code = f'pub pick {{x = {alt}}} y = {expr}\nmy p = pick {{x: {arg},}} 0\nmy q = pick(1)\n'
    (folder / f"choice{i:03}.yu").write_text(code)

extra = {
    "strings": strings(256),
    "peers": paired(32),
    "omission": defaults(64),
    "handler": Path("examples/10_effect_handler.yu").read_text(),
    "attached": Path("examples/11_attached_impl.yu").read_text(),
}
for name, code in extra.items():
    (folder / f"{name}.yu").write_text(code)

worker = (source / "probe.rs").read_text()
for before, added in [
    ("        inputs.push((None, distinct('(', ')').into()));",
     [f'        inputs.push((None, include_str!("cases/{k}.yu").into()));' for k in extra]),
    ('            ("distinct-tuple", 16),',
     [f'            ("{k}", 16),' for k in extra]),
]:
    assert worker.count(before) == 1
    worker = worker.replace(before, "\n".join([before, *added]))
(target / "probe.rs").write_text(worker)
shutil.copyfile(source / "compare.py", target / "compare.py")
