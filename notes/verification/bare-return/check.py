#!/usr/bin/env python3
"""Check bare return via the native CLI: python3 check.py /path/to/yulang."""

import argparse
from pathlib import Path
import subprocess
import tempfile


SOURCES = {
    "indented": 'sub:\n    EXIT\n    say "wrong"\n    ()\n',
    "braced": 'sub: {\n    EXIT\n    say "wrong"\n    ()\n}\n',
    "inline": 'sub: { EXIT; say "wrong"; () }\n',
    "nonfirst": 'sub:\n    say "before"\n    EXIT\n    say "wrong"\n    ()\n',
    "last": 'sub:\n    EXIT\n',
    "nested": (
        'sub:\n    say: sub:\n        EXIT\n        say "wrong"\n        ()\n'
        '    return 42\n    0\n'
    ),
    "case": (
        'pub pick(n:int) = sub:\n    case n:\n        0 if true -> EXIT\n'
        '        1 -> (EXIT)\n        _ -> ()\n    say "fallthrough"\n    ()\n'
        '(pick(0),pick(1),pick(2))\n'
    ),
    "outside_case": "case 1:\n    1 -> EXIT\n    _ -> ()\n",
    "outside": 'EXIT\n',
    "after_type": 'type meter = int\nEXIT\n',
}

OUTPUT = {
    "indented": "run roots [()]\n",
    "braced": "run roots [()]\n",
    "inline": "run roots [()]\n",
    "nonfirst": "before\nrun roots [()]\n",
    "last": "run roots [()]\n",
    "case": "fallthrough\nrun roots [((), (), ())]\n",
    "nested": "()\nrun roots [42]\n",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=lambda s: str(Path(s).resolve()))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "control.yu"

        def call(mode, src):
            path.write_text(src, encoding="utf-8")
            extra = ["--types-full"] if mode == "check" else ["--print-roots"]
            r = subprocess.run(
                [args.candidate, mode, *extra, path],
                text=True, capture_output=True, timeout=15, check=False,
            )
            return r.returncode, r.stdout, r.stderr

        for mode in ("check", "run"):
            for label, source in SOURCES.items():
                bare = call(mode, source.replace("EXIT", "return"))
                unit = call(mode, source.replace("EXIT", "return ()"))
                if label in OUTPUT:
                    assert unit == bare and bare[0] == 0, (mode, label, bare, unit)
                    if mode == "run":
                        assert bare[1] == OUTPUT[label], (label, bare)
                else:
                    # Literal source ranges have different lengths.
                    assert unit[0] == bare[0] == 1, (mode, label, bare, unit)
                    reason = lambda r: r[2].split("Unhandled(", 1)[-1]
                    assert "Unhandled(" in bare[2] and reason(bare) == reason(unit), (
                        mode, label, bare, unit,
                    )
            for condition in ("true", "false"):
                for spelling in ("return", "return ()", "(return)"):
                    src = f'sub: {{ if {condition}: {spelling} else: (); say "after"; () }}'
                    result = call(mode, src)
                    assert result[0] == 0, (mode, src, result)
                    if mode == "run":
                        before = "after\n" if condition == "false" else ""
                        assert result[1] == before + "run roots [()]\n", (src, result)
            for source, expected in (
                ("sub:\n    return\n        42\n    0\n", "run roots [42]\n"),
                ("sub 'done:\n    return 'done 42\n    0\n", "run roots [42]\n"),
                ("my return = 42\nreturn\n", "run roots [42]\n"),
                ("my f x = return\nmy return = 40+2\nf 0\n", "run roots [42]\n"),
                ("my f x = g x\nmy g x = return\nmy return = 40+2\nf 0\n",
                 "run roots [42]\n"),
                ("sub: return()\n", "run roots [()]\n"),
                ("sub: return(42)\n", "run roots [42]\n"),
                ("sub: return(42) + 1\n", "run roots [43]\n"),
                ("sub: return(42,)\n", "run roots [(42,)]\n"),
                ("sub: return(1,2)\n", "run roots [(1, 2)]\n"),
                ("mod utility:\n    pub struct return {}\n    pub value() = return\n"
                 "utility::value()\n", "run roots [return { }]\n"),
            ):
                result = call(mode, source)
                assert result[0] == 0, (mode, source, result)
                if mode == "run":
                    assert result[1] == expected, (source, result)
            early = call(mode, "my f x = return\nf 0\nmy return = 40+2\n")
            assert early[0] == 1 and 'BeforeInitialization("return")' in early[2], early
            print(f"{mode}: unit return, lexical shadowing, and explicit exit controls passed")


if __name__ == "__main__":
    main()
