#!/usr/bin/env python3
"""Compare exact builds for missing members of a known enum family.

The diagnostic must agree with the already-called form, including the
original first path tail. Unrelated constructors, companion members, the
built-in result and transparent type aliases must keep their complete results.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[3]
ENUM = "enum e:\n    c\n"
MODULE = "mod o:\n    our enum e:\n        c\n"
BAD = (
    ("local", ENUM, "e", "::missing"),
    ("qualified", MODULE, "o::e", "::e"),
    ("renamed", MODULE + "use o::e as k\n", "k", "::missing"),
)
GOOD = (
    ("local", ENUM + "our f()=case e::c: e::c -> 7\nsay: f()"),
    ("qualified", MODULE + "our f()=case o::e::c: o::e::c -> 7\nsay: f()"),
    ("renamed", MODULE + "use o::e as k\nour f()=case k::c: k::c -> 7\nsay: f()"),
    ("companion", ENUM + "mod e:\n    our missing()=7\nour f()=e::missing()\nsay: f()"),
    ("result", "our f()=case result::ok 7: result::ok n -> n, result::err _ -> 0\nsay: f()"),
    ("type alias", ENUM + "type te=e\nour f(x:te):int=case x: e::c -> 7\nsay: f e::c"),
)
# Actual higher-priority runtime members hidden by a nominal enum spelling.
GUARDS = (
    (
        "error helper",
        "error bad:\n    x\nmod child:\n    enum bad:\n        c\n    our f()=bad::wrap: 7",
        "say: case child::f():\n    result::ok n -> n\n    result::err _ -> 0",
        "7",
    ),
    (
        "built-in result",
        "enum result:\n    c\nour f()=result::ok 7",
        "say: f()",
        "ok 7",
    ),
    (
        "effect companion method",
        "act e:\n    our get: () -> int\n    our seven() = 7\nmod child:\n    enum e:\n        c\n    our f()=e::seven()",
        "say: child::f()",
        "7",
    ),
)
NEGATIVE_CONTROL = ENUM + "type te=e\nsay te::c"


def execute(binary, source):
    results = []
    for args in (["check", "--types-full", "-"], ["--print-roots", "-"]):
        proc = subprocess.run(
            [str(binary), *args], cwd=ROOT, input=source, capture_output=True,
            text=True, timeout=30, env={**os.environ, "YULANG_CACHE": "off"},
        )
        results.append({"rc": proc.returncode, "out": proc.stdout, "err": proc.stderr})
    return results


def rejects(results, diagnostic):
    return all(
        row["rc"] != 0 and not row["out"] and diagnostic in row["err"]
        for row in results
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=lambda path: Path(path).resolve())
    parser.add_argument("--before", required=True, type=lambda path: Path(path).resolve())
    args = parser.parse_args()
    failures = []

    def record(name, source, before, candidate, ok):
        print(json.dumps({"name": name, "source": source, "before": before,
                          "candidate": candidate, "ok": ok}), flush=True)
        if not ok:
            failures.append(name)

    for name, header, owner, first_tail in BAD:
        body = header + f"our f()={owner}::missing()"
        start = body.rfind(owner + "::missing") + (owner.index("::") if "::" in owner else len(owner))
        diagnostic = f'<stdin>.yu:{start}..{start + len(first_tail)}: Unknown("missing")'
        called = body + "\nsay: f()"
        dormant = body + "\nsay 1"
        before_called = execute(args.before, called)
        candidate_called = execute(args.candidate, called)
        record(name + " called", called, before_called, candidate_called,
               rejects(before_called, diagnostic) and before_called == candidate_called)
        before_dormant = execute(args.before, dormant)
        candidate_dormant = execute(args.candidate, dormant)
        record(name + " dormant", dormant, before_dormant, candidate_dormant,
               all(row["rc"] == 0 for row in before_dormant)
               and rejects(candidate_dormant, diagnostic)
               and candidate_dormant == candidate_called)

    for name, source in GOOD:
        before = execute(args.before, source)
        candidate = execute(args.candidate, source)
        record(name, source, before, candidate,
               candidate == before and all(row["rc"] == 0 for row in candidate)
               and candidate[1]["out"] == "7\nrun roots [()]\n")

    for name, header, called, output in GUARDS:
        for mode, tail, expected in (("called", called, output), ("dormant", "say 1", "1")):
            source = header + "\n" + tail
            before = execute(args.before, source)
            candidate = execute(args.candidate, source)
            record(name + " " + mode, source, before, candidate,
                   candidate == before and all(row["rc"] == 0 for row in candidate)
                   and candidate[1]["out"] == expected + "\nrun roots [()]\n")

    before = execute(args.before, NEGATIVE_CONTROL)
    candidate = execute(args.candidate, NEGATIVE_CONTROL)
    record("type alias is not constructor namespace", NEGATIVE_CONTROL, before, candidate,
           before == candidate and all(row["rc"] != 0 and not row["out"] for row in candidate))
    total = 2 * len(BAD) + len(GOOD) + 2 * len(GUARDS) + 1
    print(f"{total - len(failures)}/{total} cases passed: {failures}")
    raise SystemExit(bool(failures))


if __name__ == "__main__":
    main()
