"""Generate programs and a manifest of the inputs in their output order."""
import csv
from pathlib import Path
import sys

native = ["sqrt", "exp", "ln", "sin", "cos", "tan", "abs", "floor", "ceil", "round"]
wrapped = ["root", "exponential", "ln", "log1p", "expm1", "sigmoid"]
positive = ["0.0", "-0.0", "5e-324", "2.2250738585072014e-308", "1e-70",
            "1e-12", "0.1", "0.35", "0.5", "0.9999999999999999", "1.0", "1.5", "2.0",
            "2.5", "3.0", "3.5", "4.5", "37.0", "64.0", "709.782712893384", "710.0",
            "4503599627370495.5", "4503599627370496.0", "1.7976931348623157e308",
            "1.0/0.0", "0.0/0.0"]
negative = ["-5e-324", "-1e-12", "-0.1", "-0.5", "-1.0", "-1.5", "-2.5", "-3.5",
            "-37.0", "-745.1332191019411", "-746.0", "-1e60", "-1.0/0.0"]
others = ["-2.0", "-0.0", "0.0", "0.5", "2.0", "3.0", "1.0/0.0", "0.0/0.0"]

def batch(root, key, values, functions, args=None, module=False):
    script = ["use std::stats::numeric::*"] if module else []
    script.append("my values: list float = [" + ",".join(values) + "]")
    if args:
        script.append("my args: list float = [" + ",".join(args) + "]")
        script.append("for x in values:\n    for y in args:")
    else:
        script.append("for x in values:")
    for name in functions:
        term = (name + " x") if module else ("x." + name)
        if args:
            script.append("        say: " + term + " y")
        else:
            script.append("    say: " + term)
    entries = [(f, x, y) for x in values for y in (args or [""]) for f in functions]
    if key == "unary":
        script.append("say: float::pi")
        entries.append(("pi", "", ""))
    (root / (key + ".yu")).write_text("\n".join(script) + "\n")
    with (root / (key + ".csv")).open("w") as file:
        csv.writer(file, lineterminator="\n").writerows(entries)

def generate(root):
    root.mkdir()
    batch(root, "unary", positive + negative, native)
    batch(root, "binary", positive + negative, ["pow", "atan2"], others)
    batch(root, "stats", positive, wrapped, module=True)
    batch(root, "tails", negative, ["exponential", "expm1", "sigmoid"], module=True)
    batch(root, "local", negative[:5], ["log1p"], module=True)

if __name__ == "__main__":
    generate(Path(sys.argv[1]))
