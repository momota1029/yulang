#!/usr/bin/env python3
"""Compare two exact CLI builds for missing members of declared effect families.

Check the existing called diagnostic and the new dormant diagnostic in both
entry points, including the original family span. Unrelated controls must
retain their complete results. No unknown-family or generic enum rule is
introduced by this check.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[3]
ACT = "act ask:\n    our get: () -> int\n"
MODULE = "mod o:\n    our act ask:\n        our get: () -> int\n"
GLOBS = MODULE + MODULE.replace("mod o:", "mod p:") + "use o::*\nuse p::*\n"
SCOPED = (
    ("qualified", MODULE + "our f()=o::ask::nope()", "o", 'Unknown("nope")'),
    ("renamed", MODULE + "use o::ask as q\nour f()=q::nope()", "q", 'Unknown("nope")'),
    ("ambiguous", GLOBS + "our f()=ask::get()", "ask", 'Ambiguous("ask")'),
)
CASES = (
    ("dormant", ACT + "our f()=ask::missing()\nsay 1", "new"),
    ("annotated", ACT + "our f(): [ask] int=ask::missing()\nsay 1", "new"),
    ("called", ACT + "our f()=ask::missing()\nsay: f()", "unchanged"),
    ("known", ACT + "our f()=ask::get()\nsay 1", "good"),
    ("wrong arity", ACT + "our f()=ask::get 4\nsay 1", "arity"),
    (
        "ordinary shadow",
        ACT + "mod child:\n    mod ask:\n        our missing()=7\n"
        "    our f()=ask::missing()\nsay: child::f()",
        "good",
    ),
    ("host control", 'our f()=out::write "x"\nsay 1', "good"),
    ("ambiguous unused", GLOBS + "say 1", "good"),
)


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
    for name, source, category in CASES:
        before = execute(args.before, source)
        candidate = execute(args.candidate, source)
        if category in ("new", "unchanged"):
            start = source.index("ask::missing")
            diagnostic = f'<stdin>.yu:{start}..{start + 3}: Unknown("missing")'
            ok = rejects(candidate, diagnostic)
            if category == "new":
                ok = ok and all(row["rc"] == 0 for row in before)
            else:
                ok = ok and candidate == before
        elif category == "arity":
            start = source.index("ask::get 4")
            diagnostic = f"<stdin>.yu:{start}..{start + len('ask::get 4')}: InconsistentTypes"
            ok = candidate == before and rejects(candidate, diagnostic)
        else:
            ok = candidate == before and all(row["rc"] == 0 for row in candidate)
            if name == "known":
                ok = ok and candidate[0]["out"] == "f: () -> [ask] int\n"
                ok = ok and candidate[1]["out"] == "1\nrun roots [()]\n"
            elif name == "ordinary shadow":
                ok = ok and candidate[1]["out"] == "7\nrun roots [()]\n"
        print(json.dumps({"name": name, "category": category, "source": source,
                          "before": before, "candidate": candidate, "ok": ok}), flush=True)
        if not ok:
            failures.append(name)
    for name, body, head, cause in SCOPED:
        start = body.rfind(head + "::")
        diagnostic = f"<stdin>.yu:{start}..{start + len(head)}: {cause}"
        called = body + "\nsay: f()"
        before_called = execute(args.before, called)
        candidate_called = execute(args.candidate, called)
        for label, source, before, candidate in (
            (name + " called", called, before_called, candidate_called),
            (
                name + " dormant", body + "\nsay 1",
                execute(args.before, body + "\nsay 1"),
                execute(args.candidate, body + "\nsay 1"),
            ),
        ):
            # The owner's existing called diagnostic is the reference.
            # The baseline may already reject a particular dormant form.
            ok = rejects(before_called, diagnostic) and rejects(candidate, diagnostic)
            if source == called or rejects(before, diagnostic):
                ok = ok and candidate == before
            else:
                ok = ok and all(row["rc"] == 0 for row in before)
            print(json.dumps({"name": label, "category": "scoped", "source": source,
                              "before": before, "candidate": candidate, "ok": ok}), flush=True)
            if not ok:
                failures.append(label)
    total = len(CASES) + 2 * len(SCOPED)
    print(f"{total - len(failures)}/{total} cases passed: {failures}")
    raise SystemExit(bool(failures))


if __name__ == "__main__":
    main()
