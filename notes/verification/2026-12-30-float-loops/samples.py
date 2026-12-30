"""Generate traversal checks independently of the timing programs."""
from pathlib import Path
import runpy
import sys

inputs = runpy.run_path(str(Path(__file__).parents[1]/"2026-12-30-float-methods/inputs.py"))
xs = inputs["positive"] + inputs["negative"]

def generate(d):
    d.mkdir()
    terms = ["x."+op for op in inputs["native"]]
    terms += [f"x.{op} ({y})" for op in ("pow","atan2") for y in inputs["others"]]
    assert len(terms) == 26
    lines = ["my values: list float = [" + ",".join(xs) + "]",
             f"my items = (0..<520).map: \\i -> values[std::int::mod i {len(xs)}]",
             "my check (ds: list float) ="]
    for term in terms:
        lines.append("    say: ds.map: \\x -> " + term)
    lines.append("check items")
    (d/"points.yu").write_text("\n".join(lines)+"\n")
    lines = ["my items = (1..32768).map: \\i -> i*0.0001220703125",
             "my check (ds: list float) ="]
    for _,term,*_ in runpy.run_path(str(Path(__file__).with_name("loops.py")))["terms"]:
        lines.append("    say: ds.fold 0.0: \\a x -> a+("+term+")")
    lines.append("check items")
    (d/"reduce.yu").write_text("\n".join(lines)+"\n")

if __name__ == "__main__":
    generate(Path(sys.argv[1]))
