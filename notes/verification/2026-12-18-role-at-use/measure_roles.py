"""Compare instrumented inspect_at calls on identical source files and public types."""
from contextlib import ExitStack
from pathlib import Path
from statistics import median
import json
import subprocess
import sys
import tempfile

from role_inputs import document, EXPECTED


def inputs():
    base = Path("notes/verification")
    header = (base / "2026-12-16-type-sharing/quotation.yu").read_text().split("my eq =")[0]
    text = header + """struct blocks 'b {items:list 'b}
impl RenderBlock html (blocks str):
    type effects = []
    our f.render_block xs = xs.items.join ""
my eq = "eq"
say ((html {tag:0,}).render (manuscript::get()))
...
""" + "\n\n".join([r"前\eq;後"] * 100)
    closed = """role Inspect 'a:
    type value
    our a.inspect: int -> value
struct box {v:int}
impl Inspect box:
    type value=int
    our b.inspect n = n + b.v
our result () =
""" + "".join(f"    my x{i} = (box {{v:5}}).inspect 6\n" for i in range(255)) + "    (box {v:5}).inspect 6\n"
    script = (base / "yumark-math-script.yu").read_text().split("\n...\n")[0]
    return {"open": document(256), "closed": closed, "text": text,
            "paper": script + "\n...\n" + "$$x^2+1$$\n\n" * 100}


def request(process, path):
    print(path, file=process.stdin, flush=True)
    return json.loads(process.stdout.readline())


def errors():
    header = inputs()["closed"].split("our result")[0]
    call = "(box {v:5}).inspect 6\n"
    yield header + call.replace("6", "false")
    yield header + call.replace("5", "false")
    yield header + "struct other {v:int}\n" + call.replace("box", "other")
    yield header + "impl Inspect box:\n    type value=int\n    our b.inspect n = 0\n" + call


def compare(directory, pairs):
    with tempfile.TemporaryDirectory() as temp, ExitStack() as stack:
        runners = [stack.enter_context(subprocess.Popen(
            [directory / version], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
        )) for version in ("base", "candidate")]
        for name, source in inputs().items():
            path = Path(temp) / (name + ".yu")
            path.write_text(source)
            expected = {"open": EXPECTED["out"], "closed": "result: () -> int\n"}.get(name)
            results = [[], []]
            for trial in range(pairs + 1):
                for i in (trial % 2, 1 - trial % 2):
                    reply, stats = request(runners[i], path)
                    if "Ok" not in reply:
                        raise ValueError(name, i, reply)
                    if expected is None:
                        expected = reply["Ok"]
                    if reply["Ok"] != expected:
                        raise ValueError(name, i, expected, reply)
                    if trial:
                        ns = stats["ns"]
                        results[i].append((sum(ns), sum(ns[1:4]), ns[3], stats["constraints"][0], stats["calls"][3]))
            print(name, path.stat().st_size, flush=True)
            for data in results:
                print(data)
                for values in list(zip(*data))[:3]:
                    print(" %.3f (%.3f–%.3f)" % tuple(x/1e6 for x in (median(values), min(values), max(values))), end="")
                print(flush=True)

        # The following comparisons check diagnosis and span only.
        for src in errors():
            path = Path(temp) / "invalid.yu"
            path.write_text(src)
            before, after = [request(process, path)[0] for process in runners]
            if before != after or "Err" not in before:
                raise ValueError(src, before, after)
            print(before["Err"])


if __name__ == "__main__":
    compare(Path(sys.argv[1]).resolve(), int(sys.argv[2]) if len(sys.argv) > 2 else 3)
