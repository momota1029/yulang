"""Compare the same reference constraint through each declared standard path.

Run with the absolute path of the release yulang binary. This checks small
source programs through the CLI, separately from the frozen census.
"""

from pathlib import Path
import subprocess
import sys

PATHS = ("ref", "std::control::var::ref", "std::prelude::ref")
FORMS = (
    "{my r: HEAD ROW TYPE = VALUE; r.get()}",
    "pub r: HEAD ROW TYPE = VALUE\nr.get()",
    "{my raw = VALUE; my r: HEAD ROW TYPE = raw; r.get()}",
    "pub make (): HEAD ROW TYPE = VALUE\nmake().get()",
    "pub read (r: HEAD ROW TYPE) = r.get()\nread (VALUE)",
    "pub read () = {my r: HEAD ROW TYPE = VALUE; r.get()}\nread()",
)
VALUES = (
    ("str", '"値"', "11", '"値"'),
    ("int", "11", '"wrong"', "11"),
    ("bool", "true", '"wrong"', "true"),
    ("float", "11", '"wrong"', "11.0"),
)


def call(cli, mode, source):
    args = ["check", "--types-full", "-"] if mode == "type" else ["run", "--print-roots", "-"]
    return subprocess.run(
        [cli, *args], input=source + "\n", text=True, capture_output=True,
        encoding="utf-8", timeout=8, check=False,
    )


def program(form, head, row, scalar, payload):
    value = f"ref {{run: \\f -> {{f {payload}; ()}}}}"
    return (form.replace("HEAD", head).replace("ROW", row)
            .replace("TYPE", scalar).replace("VALUE", value))


def open_locals(cli):
    local = '{my $buffer = ("start",); my r: HEAD _ _ = &buffer; r.get()}'
    custom = r"""act ask:
    our get: () -> str
pub observe() = {my r: HEAD _ _ = ref {run: \f -> {f (ask::get()); ()}}; r.get()}
catch observe(): ask::get(), k -> k "start" """.rstrip()
    mixed = """pub get(c: bool) = {
    my $cell = 7
    my r: HEAD _ _ = if c: &cell else: 0
    r.get()
}
get(true)"""
    for head in PATHS:
        for form, types, root in (
            (local, "", '("start",)'),
            (custom, "observe: () -> [ask] str\n", '"start"'),
        ):
            src = form.replace("HEAD", head)
            checked, ran = (call(cli, mode, src) for mode in ("type", "run"))
            assert (checked.returncode, checked.stdout, checked.stderr) == (0, types, ""), checked
            assert (ran.returncode, ran.stdout, ran.stderr) == (
                0, f"run roots [{root}]\n", "",
            ), ran
        plain = "{my r: HEAD _ _ = 0; r}"
        for mode in ("type", "run"):
            r = call(cli, mode, mixed.replace("HEAD", head))
            assert r.returncode == 1 and not r.stdout and "InconsistentTypes" in r.stderr, r
            r = call(cli, mode, plain.replace("HEAD", head))
            assert r.returncode == 1 and not r.stdout, r
            detail = "type shape `int` is not compatible with required shape `ref`"
            assert detail in r.stderr, r
            kind = "InconsistentTypes" if mode == "type" else "compile error [yulang.lowering]"
            assert kind in r.stderr, r
    for mode in ("type", "run"):
        r = call(cli, mode, local.replace("HEAD", "absent::ref"))
        assert r.returncode == 1 and 'Unknown("absent")' in r.stderr, r


def main():
    cli = str(Path(sys.argv[1]).resolve(strict=True))
    passed = rejected = 0
    for form in FORMS:
        for row in ("_", "'e"):
            for scalar, acceptable, wrong, root in VALUES:
                short = call(cli, "type", program(form, PATHS[0], row, scalar, acceptable))
                assert short.returncode == 0 and not short.stderr, short
                for head in PATHS:
                    source = program(form, head, row, scalar, acceptable)
                    typed, ran = [call(cli, mode, source) for mode in ("type", "run")]
                    assert (typed.returncode, typed.stdout, typed.stderr) == (
                        0, short.stdout, "",
                    ), (source, typed)
                    assert (ran.returncode, ran.stdout, ran.stderr) == (
                        0, f"run roots [{root}]\n", "",
                    ), (source, ran)
                    passed += 1
                    source = program(form, head, row, scalar, wrong)
                    typed, ran = [call(cli, mode, source) for mode in ("type", "run")]
                    assert all(r.returncode == 1 and "InconsistentTypes" in r.stderr
                               for r in (typed, ran)), (source, typed, ran)
                    rejected += 1
    open_locals(cli)
    print(f"{passed} typed and ran with matching values; {rejected} rejected in both modes")


if __name__ == "__main__":
    main()
