"""Check process exit status and both streams for identical input paths."""
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


def cases():
    # Compare whole lists, including the last partial column and signed results.
    for name, f in (
        ("affine", "if i < 517: 3*i+1 else: i-7"),
        ("mixed", "if i < 5: 0.25*(1-i) else: (i-70)/11.0"),
        ("choice", "if i<129: (if i<23: 1 else: 2) else: 3"),
        ("widen", "if i==33217: i+9223372036854775807 else: i*i"),
        ("convert", "1.0*(i+9007199254740980)"),
        ("exceptional", "1.0/((i-34555)*0.0)"),
    ):
        yield name, f"""my body i = {f}
my run f = ((-13)..<35003).map: \\i -> f i
say: run body
""", None, None
    yield "summaries", r"""use std::stats::*
my xs = (0..<35001).map: \i ->
    if i==0: 1.0e20 else if i==35000: -1.0e20 else: 1.0
say (sum xs, mean xs)
my ys = (0..<35001).map: \i -> 0.25*i-40.0
say (mean ys, minimum ys, maximum ys)
""", None, None
    yield "bad-value", r"""use std::stats::*
my xs = (0..<35001).map: \i -> if i==34555: 0.0/0.0 else: 1.0*i
say 17
say: mean xs
""", None, b"stats: expected finite values"
    yield "tuple", r"""my step (s,a,k) i =
    if i<34000: (a,s+i,k+1)
    else: (s+a,s,k+1)
my zero = (0,1,0)
say: (0..<35001).fold zero step
say zero
""", None, None
    yield "grids", r"""my run k cols =
    my read i j = (k*i-j)/13.0
    my a = ((-4)..<266).map: \i -> (0..<cols).map: \j -> read i j
    say a
    say: ((-4)..<266).fold 0.0: \s i -> (0..<cols).fold s: \t j -> read i j-t
run 7 3
run (-2) 127
run 0 128
run 12 129
""", None, None
    yield "late", r"""my f i =
    if i==32991: builtin::abort "first"
    if i==32992: builtin::abort "second"
    i*7
say 29
say: (0..<34000).map: \i -> f i
""", None, b"first"
    yield "row", r"""my f i j =
    if i==312 and j==5: builtin::abort "first matrix entry"
    if i==313 and j==0: builtin::abort "second matrix entry"
    i-j
say 7
say: (0..<340).fold 1: \s i -> (0..<128).fold s: \a j -> a+f i j
""", None, b"first matrix entry"
    yield "effects", r"""act bit:
    our coin: () -> bool
my twice(action: [bit] _) = catch action:
    bit::coin(), k -> twice(k true) + twice(k false)
my xs = (0..<260).map: \i -> (0..<129).map: \j -> 1.0*(i+j)
say: twice:
    my a = if bit::coin(): xs[10] else: xs[258]
    a + xs[0]
say xs[10]
""", None, None
    for depth in (4, 64):
        yield f"depth-{depth}", r"""my f n = if n<1: 0 else: 1+f(n-1)
say: (0..<35000).fold 0: \a i -> if i<123: a+i else: a-i
say: f 12
""", depth, b"call depth exceeded" if depth == 4 else None


def run(binary, path, depth, args=(), home=None):
    command = [binary, "run"]
    if depth:
        command.extend(["--depth", str(depth)])
    env = dict(os.environ, YULANG_CACHE="off")
    if home:
        env.pop("YULANG_CACHE")
        env["XDG_CACHE_HOME"] = str(home)
    # The reference implementation of distribution quantiles can take
    # substantially longer than a small arithmetic example.
    result = subprocess.run([*command, path, *args], capture_output=True, timeout=300,
                            env=env)
    return result.returncode, result.stdout, result.stderr


def saved_images(folder, binaries):
    # Reuse one entry path and cache across compiler revisions and features.
    home = folder / "cache"
    home.mkdir(mode=0o700)
    (folder / "choice.yu").write_text("pub pick i = if i < 3000: i else: 0-i\n")
    path = folder / "shared.yu"
    pure = r"""use mod choice::*
say: (0..<40000).fold 0: \s i -> s+pick i
"""
    path.write_text(pure)
    total = sum(i if i < 3000 else -i for i in range(40000))
    for binary in [*binaries, binaries[0]]:
        stamp = None
        for _ in range(2):
            actual = run(binary, path, None, home=home)
            if actual != (0, f"{total}\n".encode(), b""):
                raise ValueError(f"{binary} failed on a shared cache: {actual!r}")
            image, = (home / "yulang/checked").glob("*.yuc")
            info = image.stat()
            current = (info.st_ino, info.st_mtime_ns, info.st_size)
            if stamp is not None and current != stamp:
                raise ValueError(f"{binary} replaced a current image")
            stamp = current
    # Host actions cannot be serialized. A saved image from the pure
    # revision must never hide a fresh request at this same path.
    path.write_text(pure + "say (args::get())\n")
    for binary in binaries:
        for arg in ("apple", "pear"):
            actual = run(binary, path, None, ("--", arg), home)
            if actual != (0, f"{total}\n[{arg}]\n".encode(), b""):
                raise ValueError(f"{binary} reused a stale image: {actual!r}")
    print("shared cache", flush=True)


def examples(folder, binaries):
    collect = Path(__file__).resolve().parents[1] / "2026-12-22-cps-stats.py"
    inputs = folder / "inputs"
    runpy.run_path(str(collect))["collect"](inputs)
    subprocess.run(["Rscript", "--vanilla", "-e",
                    "write.csv(datasets::iris,'iris.csv',row.names=FALSE)\n"
                    "write.csv(datasets::airquality,'airquality.csv',row.names=FALSE)"],
                   cwd=folder, check=True, timeout=30)
    for group, paths in [
        ("stats", Path("examples/stats").glob("*.yu")),
        ("bioc", Path("examples/bioc").glob("*.yu")),
        ("bioc-files", Path("examples/bioc/files").glob("*.yu")),
        ("guide", (inputs / "guide").glob("*.yu")),
        ("methods", (inputs / "batches").glob("*.yu")),
        ("bindings", [inputs / "exports.yu"]),
    ]:
        paths = sorted(paths)
        if not paths:
            raise ValueError(f"empty group {group}")
        for index, path in enumerate(paths, start=1):
            if index % 20 == 0:
                print(f"{group} {index}/{len(paths)}", flush=True)
            args = ()
            if group == "stats" and path.stem in ("airquality", "iris"):
                args = ("--", folder / (path.stem + ".csv"))
            expected = run(binaries[0], path, None, args)
            rc, out, err = expected
            if rc or not out or err:
                raise ValueError(f"baseline {path} failed: {rc} {err[:400]!r}")
            if group == "bindings" and out != b"3.0\n2.0\n":
                raise ValueError("unexpected exports")
            for binary in binaries[1:]:
                if run(binary, path, None, args) != expected:
                    raise ValueError(f"{binary} disagrees on {path}")
        print(f"{len(paths)} {group} matched", flush=True)


def main():
    if len(sys.argv) != 4 and not (len(sys.argv) == 5 and sys.argv[4] == "--examples"):
        sys.exit("usage: equivalence.py OLD_YULANG NEW_YULANG JIT_YULANG [--examples]")
    with tempfile.TemporaryDirectory() as folder:
        saved_images(Path(folder), sys.argv[1:4])
        if len(sys.argv) == 5:
            examples(Path(folder), sys.argv[1:4])
        for name, source, depth, error in cases():
            path = Path(folder) / (name + ".yu")
            path.write_text(source, encoding="utf-8")
            result = run(sys.argv[1], path, depth)
            code, stdout, stderr = result
            if error is None:
                ok = code == 0 and not stderr
            else:
                ok = code > 0 and error in stderr
            if not stdout or not ok:
                raise ValueError(f"invalid baseline for {name}: {code} {stderr[:400]!r}")
            for binary in sys.argv[2:4]:
                if run(binary, path, depth) != result:
                    raise ValueError(f"{binary} disagrees on {name}")
            print(name, code, len(stdout), len(stderr), flush=True)


if __name__ == "__main__":
    main()
