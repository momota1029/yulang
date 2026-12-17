#!/usr/bin/env python3
"""Compare a list's continuation argument with the equivalent explicit lambda."""
from pathlib import Path
import argparse
import subprocess
import tempfile


CALLS = (
    ("ignored", "skip", "11", "say 99;25", "", "[11]", "list int"),
    ("chosen", "invoke", "k(5)", "say x;x+1", "5\n", "[6]", "[out] list int"),
)

ORDINARY = (
    ("value", "my do = 9", "do", "[9]"),
    ("callee", "my do n=30", "do 5", "[30]"),
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("yulang", type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "continuation.yu"

        def check(name, source, stdout, root, result):
            path.write_text(source, encoding="utf-8")
            for cmd, option, expected in (
                ("check", "--types-full", f"{name}: () -> {result}\n"),
                ("run", "--print-roots", stdout + f"run roots [{root}]\n"),
            ):
                r = subprocess.run(
                    [args.yulang, cmd, option, path],
                    capture_output=True, text=True, timeout=15, check=False,
                )
                assert (r.returncode, r.stdout, r.stderr) == (0, expected, ""), (cmd, name, source, r)

        for name, f, body, rest, stdout, root, result in CALLS:
            prelude = f"my do n=30\nmy {f} k={body}\n"
            implicit = prelude + f"our {name}()={{my x=[{f} do]; {rest}}}\n{name}()\n"
            explicit = prelude + f"our {name}()=[{f} (\\x -> {{{rest}}})]\n{name}()\n"
            check(name, explicit, stdout, root, result)
            check(name, implicit, stdout, root, result)
        for name, binding, element, root in ORDINARY:
            source = f"{binding}\nour {name}()={{my xs=[{element}];xs}}\n{name}()\n"
            check(name, source, "", root, "list int")
    print("CLI: two list continuations agree with explicit lambdas; values and callees named do are unchanged.")


if __name__ == "__main__":
    main()
