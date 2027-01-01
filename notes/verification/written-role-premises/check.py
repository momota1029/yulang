#!/usr/bin/env python3
"""Check the lexical source of explicit role premises using a native Yuami executable."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile


FIXTURES = Path(__file__).resolve().parents[3] / "crates/yu-core/tests/fixtures"
LIB = (FIXTURES / "role-premise-library.yu").read_text()
CHILD = (FIXTURES / "role-premise-child.yu").read_text()
GET = """use realm/ops::marker as token
our get(x: 'a) =
    where 'a: secret
    x.readout
say: get 1
"""


def cases():
    for access in ("our ", "", "my "):
        lib = LIB.replace("our role", access + "role", 1)
        for name, body in [("called", GET), ("constant body", GET.replace("x.readout", "8")),
                           ("uncalled", GET.replace("say: get 1", "say 11"))]:
            yield access + name, {"ops.yu": lib, "main.yu": body}, None, ("main.yu", " secret")
        yield access + "wrapper", {"ops.yu": lib, "main.yu": "use realm/ops::inside as call\nsay: call 1\n"}, "7\n", None
    yield "public role", {"ops.yu": LIB.replace("our role", "pub role", 1), "main.yu": GET}, "7\n", None
    yield "absent name", {"ops.yu": LIB, "main.yu": GET.replace("'a: secret", "'a: absent")}, None, ("main.yu", " absent")
    yield "inline module in the same band", {"main.yu": CHILD}, "7\n", None
    yield "private lexical ancestor", {"main.yu": CHILD.replace("our role", "my role", 1)}, "7\n", None
    foreign = GET.replace("our get", "pub get").replace("say: get 1\n", "")
    yield "error in an imported binding", {"ops.yu": LIB, "caller.yu": foreign,
           "main.yu": "use realm/caller::get as run_it\nsay: run_it 1\n"}, None, ("caller.yu", " secret")

    yield "prefix role arguments", {"ops.yu": LIB,
           "main.yu": GET.replace("'a: secret", "secret 'a")}, None, ("main.yu", " secret 'a", 'Unknown("secret")')
    yield "visible role retains arity error", {"ops.yu": LIB.replace("our role", "pub role", 1),
           "main.yu": GET.replace("'a: secret", "'a: secret('a)")}, None, ("main.yu", " secret('a)", "Arity")
    type_role = "our role secret 'a:\n    type item\npub marker = 1\n"
    yield "hidden associated-type-only role", {"ops.yu": type_role,
           "main.yu": GET.replace("x.readout", "8")}, None, ("main.yu", " secret")
    child = CHILD.replace("say: child::get 1", "pub evaluate() = child::get 1")
    yield "imported wrapper calls its own child", {"ops.yu": child,
           "main.yu": "use realm/ops::evaluate as outer\nsay: outer()\n"}, "7\n", None
    other = "pub role Extra 'a:\n    pub a.add: int\n"
    entry = GET.replace("'a: secret", "'a: Add").replace("x.readout", "8")
    own_add = LIB.replace("secret", "Add").replace("readout", "add")
    yield "hidden Add's own add does not compete", {"ops.yu": own_add, "main.yu": entry}, "8\n", None
    yield "hidden Add's own add cannot supply bool arithmetic", {"ops.yu": own_add,
           "main.yu": entry.replace("get 1", "get true")}, None, ("main.yu", "say: get true", "InconsistentTypes")
    for name, library in [("absent Add", "pub marker = 1\n"), ("hidden Add", LIB.replace("secret", "Add"))]:
        yield name + " with a visible add member", {"ops.yu": library + other,
               "main.yu": entry}, None, ("main.yu", " Add")
    for role in ("Display", "Debug", "Eq", "Add"):
        src = GET.replace("'a: secret", "'a: " + role).replace("x.readout", "8")
        # Eq/formatting cover bool; Add covers int, not bool.
        outside = src if role == "Add" else src.replace("get 1", "get true")
        lib = LIB.replace("secret", role)
        yield "implicit standard " + role, {"ops.yu": lib, "main.yu": outside}, "8\n", None
        # An in-band constant body still requires the declared int-only role.
        inside = src.partition("\n")[2].replace("get 1", "get true")
        yield "same-band user " + role, {"main.yu": lib + inside}, None, (
            "main.yu", "say: get true", f'Unknown("{role}")')



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    binary = parser.parse_args().executable.resolve()
    count = 0
    for name, files, out, error in cases():
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for file, source in files.items():
                (root / file).write_text(source)
            env = dict(os.environ, YUAMI_CACHE="off", YULANG_CACHE="off",
                       YUAMI_LIB_DIR=str(root / "lib"), HOME=str(root / "home"))
            for command in ("check", "run"):
                result = subprocess.run([binary, command, "main.yu"], cwd=root, env=env,
                                        text=True, capture_output=True, timeout=40)
                if error:
                    file, needle, *details = error
                    source = files[file]
                    at = source.index(needle, source.index("where"))
                    begin = len(source[:at].encode())
                    end = begin + len(needle.encode())
                    cause = details[0] if details else f'Unknown("{needle.strip()}")'
                    want = f'{file}:{begin}..{end}: {cause}'
                    ok = result.returncode == 1 and not result.stdout and want in result.stderr
                else:
                    ok = (result.returncode == 0 and not result.stderr
                          and result.stdout == (out if command == "run" else ""))
                if not ok:
                    raise AssertionError((name, command, result.returncode, result.stdout, result.stderr))
                count += 1
    # Reuse one checked-image cache and path; only the dependency changes.
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "main.yu").write_text(GET)
        env = dict(os.environ, YUAMI_CACHE="on", YULANG_CACHE="on",
                   XDG_CACHE_HOME=str(root / "cache"), HOME=str(root / "home"))
        for access in ("pub", "our", "pub"):
            (root / "ops.yu").write_text(LIB.replace("our role", access + " role", 1))
            for cmd in ("check", "run"):
                result = subprocess.run([binary, cmd, "main.yu"], cwd=root, env=env,
                                        capture_output=True, text=True, timeout=40)
                if access == "our":
                    assert result.returncode == 1 and not result.stdout and 'Unknown("secret")' in result.stderr, result
                else:
                    assert result.returncode == 0 and not result.stderr and result.stdout == ("7\n" if cmd == "run" else ""), result
                count += 1
    print(f"Written role premises: {count} native check/run results passed.")


if __name__ == "__main__":
    main()
