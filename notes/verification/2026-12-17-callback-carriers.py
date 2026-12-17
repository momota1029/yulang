"""Check callback protection through products, aliases and late arrow shapes."""

import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import runpy
import subprocess
import tempfile

# Share the two independent oracles, the closed integer scheme check and
# the failure counters with the deep input suite.
deep = runpy.run_path(str(Path(__file__).with_name("2026-12-17-deep-callbacks.py")))
GRANTS = deep["GRANTS"]
CLIENT = r"(\b -> b read)"


def parameter(name, grant):
    row, _ = GRANTS[grant]
    return f"({name}: _ -> [{row}] _)" if row else name


def products():
    # A function supplied as a field inherits the protection of the
    # unannotated argument. Projection alone does not discharge it.
    for grant in GRANTS:
        for name, body, value in [
            ("record", "r.f@", f"{{f:{CLIENT},}}"),
            ("tuple", "{my (f,n) = r; f@}", f"({CLIENT},0)"),
            ("nested", "{my (f,n) = r.p; f@}", f"{{p:({CLIENT},0),}}"),
            ("alias", "{my f = r.f; f@}", f"{{f:{CLIENT},}}"),
            ("curried", "r.f 0@", rf"{{f:\i -> {CLIENT},}}"),
        ]:
            # The @ marks the application site inside h. In the second
            # case h returns before expose is supplied.
            inside = "our h r = " + body.replace("@", " expose")
            outside = "our h r = " + body.replace("@", "")
            yield f"{name}-{grant}", grant, "n", inside, f"h {value}"
            yield f"{name}-out-{grant}", grant, "", outside, f"(h {value}) expose"


def late_arrows():
    # With no annotation, apply knows only a type variable for q.
    # The grant on relay's argument cannot override apply's protection.
    for outer, inner in product(GRANTS, repeat=2):
        relay = f"our relay {parameter('q', inner)} = q expose"
        apply = f"our apply c {parameter('q', outer)} = c q"
        grants = outer + inner
        yield "apply-" + grants, "w", grants, f"{relay}\n{apply}", f"apply relay {CLIENT}"

        # Keep apply polymorphic and pass it a callback from a third
        # function. The middle argument still has no grant.
        wrapper = f"our apply c q = c q\nour h {parameter('q', outer)} = apply relay q"
        yield "wrap-" + grants, "w", outer + "n" + inner, f"{relay}\n{wrapper}", f"h {CLIENT}"


def aliases():
    identity = "our id x = x"
    for grant in GRANTS:
        q = parameter("q", grant)
        definition = f"{identity}\nour h (c: _ -> [_] _) {q} = c q"
        call = f"h id {CLIENT}"
        yield "identity-" + grant, "w", grant, definition + " expose", call
        yield "identity-out-" + grant, "w", "", definition, f"({call}) expose"

        for name, alias in [("inline", r"(\z -> z) q"), ("named", "id q")]:
            inside = rf"(\{q} -> {alias} expose) {CLIENT}"
            outside = rf"((\{q} -> {alias}) {CLIENT}) expose"
            yield f"{name}-{grant}", "w", grant, identity, inside
            yield f"{name}-out-{grant}", "w", "", identity, outside


def check(yulang, directory, replay):
    total = Counter()
    for group in [products, late_arrows, aliases]:
        counts = Counter()
        for name, expose, active, definitions, call in group():
            path = directory / f"{name}.yu"
            prelude = deep["PRELUDE"].replace("(f: _ -> [_] _)", parameter("f", expose))
            source = f"{prelude}{definitions}\nour user() = {call}\nsay (run(7,8,user()))\n"
            path.write_text(source, encoding="utf-8")
            failures = deep["check_case"](yulang, path, expose + active, counts)
            if failures:
                counts["failed"] += 1
                print(f"FAIL {path.name}: {'; '.join(failures)}\n{source}", flush=True)
        deep["report"](group.__name__, counts)
        total.update(counts)
    deep["report"]("total", total)
    if total["failed"]:
        raise SystemExit(1)
    if replay:
        root = Path(__file__).resolve().parents[2]
        subprocess.run(
            [root / "lean/check-visibility.sh", *sorted(directory.glob("*.yu"))],
            check=True,
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("yulang", type=Path)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        check(args.yulang.resolve(), Path(folder), args.lean)
