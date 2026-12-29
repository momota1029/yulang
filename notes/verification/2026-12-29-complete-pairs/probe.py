"""Expose selection plans and copies while changing only the bound argument."""
from pathlib import Path
import os
import sys
import subprocess

sys.path.insert(0, str(Path.cwd() / "tools/script-time"))
import compare


def write(out, case, n):
    module = Path("lib/std/stats.yu").read_text()
    std = module[module.index("my selected_pair"):module.index("pub weighted_pvariance")]
    local = std[:std.index("        my add ids")]
    if case == "base":
        local = std
    else:
        if case in ("pick", "empty", "flat"):
            code = r"""my pick (column:list float) =
    my add a i = if keep i: a+[column[i]] else: a
    my initial = (0..<start).map: \i -> column[i]
    (start+1..<n).fold initial add
(pick xs,pick ys)
"""
            if case == "empty":
                code = code.replace("(start+1..<n).fold initial", "(0..<n).fold []")
            if case == "flat":
                local = "my pick keep (column:list float) start n =\n" + code.split("\n",1)[1].split("(pick xs")[0] + "\n" + local
                code = "(pick keep xs start n,pick keep ys start n)\n"
        elif case in ("twice", "twice-empty"):
            code = r"""my add a i = if keep i: a+[xs[i]] else: a
my other a i = if keep i: a+[ys[i]] else: a
my x0 = (0..<start).map: \i -> xs[i]
my y0 = (0..<start).map: \i -> ys[i]
my x = (start+1..<n).fold x0 add
my y = (start+1..<n).fold y0 other
(x,y)
"""
            if case == "twice-empty":
                for name in ("x0","y0"):
                    code = code.replace("(start+1..<n).fold " + name, "(0..<n).fold []")
        else:
            raise ValueError(case)
        local += "".join("        "+line+"\n" for line in code.splitlines())
    src = local + rf"""
my complete (left:list bool) (right:list bool) (xs:list float) (ys:list float) =
    my n = builtin::length xs
    my keep i = left[i] and right[i]
    selected_pair n keep xs ys
my xs = (0..<{n}).map: \i -> 0.25*i-1024.0
my ys = (0..<{n}).map: \i -> 1.0+i*0.0625
my l = (0..<{n}).map: \i -> not (std::int::mod(i,89) == 1)
my r = (0..<{n}).map: \i -> i < {n-100}
my (u,v) = complete l r xs ys
say (builtin::length u, builtin::length v, u[0], v[builtin::length v - 1])
"""
    path = out / f"{case}-{n}.yu"
    path.write_text(src)
    ids = [i for i in range(n-100) if i % 89 != 1]
    target = path.with_suffix(".out")
    target.write_text(str((len(ids),len(ids),-1024.0,1.0+ids[-1]*0.0625))+"\n")
    return path, target


def run(lib, folder, n, jobs):
    folder.mkdir(exist_ok=True)
    exe = folder / "observe"
    if not exe.exists():
        compare.compile_worker(lib, exe, "invocations.rs", externs=("mimalloc",),
                               cfgs=("column_counts", "list_counts"))
    os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
    for name in jobs:
        src, expected = write(folder, name, n)
        sub = subprocess.run([exe,src,expected, "observed"],input=b"",timeout=70,
                             stdout=subprocess.PIPE)
        sub.check_returncode()


if __name__ == "__main__":
    run(Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]), sys.argv[4:])
