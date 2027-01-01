#!/usr/bin/env python3
"""Compare a role hidden in another band with absence at the same use site."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile


MARKER = "pub marker = 1\n"
IMPORT = "use realm/ops::marker\n"
ROLE = """our role secret 'a:
    pub a.readout: int
impl int: secret:
    our x.readout = 7
"""
WRAPPER = "pub inside x = x.readout\n"
READ = "say: (1).readout\n"
LOOSE = "our get x = x.readout\nsay: get 1\n"
OTHER = """pub role Other 'a:
    pub a.readout: int
impl Other int:
    our x.readout = 19
"""
FIELD = "our get x = x.readout\nmy item = {readout: 91,}\nsay: get item\n"
INDEX = """our role Index 'container 'key:
    type value
    pub container.index: 'key -> value
impl Index int int:
    type value = int
    our x.index i = 77
"""


def operation(role, method, ty, value):
    return f"""our role {role} 'a:
    pub a.{method}: 'a -> {ty}
impl {role} int:
    our x.{method} y = {value}
"""


def run(exe, library, source, command, root, cached=False):
    (root / "ops.yu").write_text(library)
    (root / "main.yu").write_text(source)
    env = dict(os.environ, HOME=str(root / "home"), XDG_CACHE_HOME=str(root / "cache"),
               YUAMI_LIB_DIR=str(root / "lib"))
    cache = "on" if cached else "off"
    env.update(YUAMI_CACHE=cache, YULANG_CACHE=cache)
    p = subprocess.run([exe, command, "main.yu"], cwd=root, env=env, text=True,
                       capture_output=True, timeout=45)
    return p.returncode, p.stdout, p.stderr


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    args = parser.parse_args()
    exe = args.executable.resolve()
    count = 0

    def expect(source, library, want):
        nonlocal count
        with tempfile.TemporaryDirectory() as tmp:
            for command in ("check", "run"):
                actual = run(exe, library, source, command, Path(tmp))
                expected = (0, want if command == "run" else "", "")
                assert actual == expected, (source, command, actual, expected)
                count += 1

    def matches_absent(source, library, want=None, extra=""):
        nonlocal count
        with tempfile.TemporaryDirectory() as tmp:
            for command in ("check", "run"):
                root = Path(tmp)
                baseline = run(exe, extra + MARKER, IMPORT + source, command, root)
                if want is None:
                    assert baseline[0] == 1 and not baseline[1] and baseline[2], (source, baseline)
                else:
                    assert baseline == (0, want if command == "run" else "", ""), (source, baseline)
                actual = run(exe, library + extra + MARKER, IMPORT + source, command, root)
                assert actual == baseline, (source, command, actual, baseline)
                count += 2

    for modifier in ("our ", "", "my "):
        library = ROLE.replace("our role", modifier + "role", 1)
        for source in (READ, LOOSE, "our never() = (1).readout\nsay 3\n"):
            matches_absent(source, library)
        matches_absent(LOOSE, library, "19\n", OTHER)
        matches_absent(FIELD, library, "91\n")
        expect("use realm/ops::inside\nsay: inside 1\n", library + WRAPPER, "7\n")
        expect(library + WRAPPER + "say: inside 1\n", "", "7\n")
    expect(IMPORT + LOOSE, ROLE.replace("our role", "pub role") + MARKER, "7\n")
    for role, name, ty, val, expected in (
        ("Add", "add", "'a", "777", "3"), ("Eq", "eq", "bool", "true", "false"),
    ):
        library = operation(role, name, ty, val)
        source = f"say: (1).{name}(2)\n"
        matches_absent(source, library, expected + "\n")
        matches_absent(source, ROLE.replace("secret", role), expected + "\n")
        expect(IMPORT + source, library.replace("our role", "pub role") + MARKER, val + "\n")
    for role, method in (("Display", "show"), ("Debug", "debug")):
        library = (ROLE.replace("secret", role).replace("readout", method)
                   .replace(": int\n", ": str\n").replace("= 7", '= "hidden"'))
        for source in (f"say: (1).{method}\n", f"our read x = x.{method}\nsay: read 1\n",
                       "say 1\n"):
            matches_absent(source, library, "1\n")
    for source in ("say: (1).index(0)\n", "say: (1)[0]\n"):
        matches_absent(source, INDEX)
        expect(IMPORT + source, INDEX.replace("our role", "pub role") + MARKER, "77\n")
        expect(INDEX + source, "", "77\n")
    matches_absent("say: [1,2].index(0)\n", INDEX)
    matches_absent("say: [1,2][0]\n", INDEX, "1\n")
    matches_absent("say: [1,2].fold 0 \\a b -> a + b\n",
                   ROLE.replace("readout", "fold"), "3\n")
    # A private role cannot displace a standard list method when bundled
    # code reads fold on behalf of map's caller.
    matches_absent("say: [1,2].map \\x -> x + 1\n",
                   ROLE.replace("our role", "my role").replace("readout", "fold"), "[2, 3]\n")
    # Imports and entry cache keys are unchanged; the access keyword alone changes.
    with tempfile.TemporaryDirectory() as tmp:
        for visibility, allowed in (("pub", True), ("our", False), ("pub", True)):
            for command in ("check", "run"):
                result = run(exe, ROLE.replace("our role", visibility + " role") + MARKER,
                             IMPORT + READ, command, Path(tmp), cached=True)
                if allowed:
                    assert result == (0, "7\n" if command == "run" else "", ""), result
                else:
                    assert result[0] == 1 and not result[1] and result[2], result
                count += 1
    print(f"Role selection: {count} native check/run results passed.")


if __name__ == "__main__":
    main()
