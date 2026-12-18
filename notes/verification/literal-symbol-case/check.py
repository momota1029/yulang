#!/usr/bin/env python3
"""Run the checked and executed sides of a payload-free, literal symbol case."""
import argparse
from pathlib import Path
import subprocess
import tempfile


BODY = """our result() = case (:ready):
    :waiting -> {say 99; 2}
    :ready -> 7
    _ -> {say 98; 5}
result()
"""
GUARD = BODY.replace(":waiting -> {say 99; 2}", ":waiting if {say 99; true} -> 2").replace("{say 98; 5}", "5")
RUN = BODY.replace(":ready -> 7", ":ready -> {say 7; 7}")
JOIN = BODY.replace("{say 99; 2}", "2").replace("{say 98; 5}", '"text"')
BAD = BODY.replace("{say 98; 5}", "{my v: int = true; v}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("yulang", type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        p = Path(temp) / "literal-symbol-case.yu"

        def call(source, mode):
            p.write_text(source, encoding="utf-8")
            flag = "--types-full" if mode == "check" else "--print-roots"
            return subprocess.run(
                [args.yulang, mode, flag, p], text=True, capture_output=True, timeout=15
            )

        for source, typ, output in (
            (BODY, "() -> [out] int", ""),
            (GUARD, "() -> [out] int", ""),
            (RUN, "() -> [out] int", "7\n"),
            (JOIN, "() -> int | str", ""),
        ):
            c = call(source, "check")
            assert (c.returncode, c.stdout, c.stderr) == (0, f"result: {typ}\n", ""), c
            r = call(source, "run")
            assert (r.returncode, r.stdout, r.stderr) == (0, output + "run roots [7]\n", ""), r
        for mode in ("check", "run"):
            err = call(BAD, mode)
            assert err.returncode == 1 and err.stdout == "", err
            assert "InconsistentTypes" in err.stderr and "bool is not int" in err.stderr, err
    print("CLI: literal symbol case checks every arm and only runs the selected guard or body.")


if __name__ == "__main__":
    main()
