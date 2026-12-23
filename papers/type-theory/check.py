"""Check the examples in both essays with Python 3 and the Yulang CLI."""

import os
from pathlib import Path
import subprocess
import sys

EXAMPLES = Path(__file__).resolve().parent / "examples"
YULANG = os.environ.get("YULANG", "yulang")


def source(name):
    return (EXAMPLES / name).read_text(encoding="utf-8")


def run(command, code):
    return subprocess.run(
        command, input=code, text=True, capture_output=True, timeout=30, encoding="utf-8"
    )


def check(code, *types, output):
    typed = run([YULANG, "check", "--types", "-"], code)
    if typed.returncode or not set(types).issubset(typed.stdout.splitlines()):
        raise AssertionError((code, types, typed))
    executed = run([YULANG, "run", "-"], code)
    if executed.returncode or executed.stdout != output:
        raise AssertionError((code, output, executed))


def rejected(code, diagnostic):
    result = run([YULANG, "check", "--types", "-"], code)
    if result.returncode != 1 or diagnostic not in result.stderr:
        raise AssertionError((code, diagnostic, result))


def check_effects():
    check(source("coin.yu"),
          "bit: () -> [flip] int", "shared: () -> [flip] int",
          "fresh: () -> [flip] int",
          "collect: 'a [flip, 'r] -> ['r] list 'a",
          "once_true: 'a ['r[flip]] -> ['r] 'a",
          "remaining: () -> [flip] int",
          "left_deep: () -> [flip] int", "right_deep: () -> [flip] int",
          output="[2, 0]\n[2, 1, 1, 0]\n[2, 1]\n[2, 1, 0]\n[2, 1, 0]\n[2, 1]\n[2]\n")
    nested = source("nested.yu")
    check(nested, "inside: (() -> ['e] int) -> ['e] list int",
          "nested: () -> list (list int)",
          output="[[2, 1], [2, 0], [1, 1], [1, 0]]\n")
    check(nested.replace("f: () -> int", "f: () -> [flip] int"),
          "inside: (() -> ['e[flip]] int) -> ['e] list int",
          "nested: () -> list (list int)", output="[[2, 1, 1, 0]]\n")
    print("Verified sharing, shallow resumption, both permissions and the list counterexample.")


def main():
    check_effects()
    separate = ". | total,42\n"
    together = " | total,.42\n"
    redirect = source("redirect.py")
    writer = redirect.replace("    with redirect_stdout(buf):\n", "").replace(
        "        ", "    "
    ).replace('end="")', 'end="", file=buf)', 2)
    for script, output in [(redirect, together), (writer, separate)]:
        result = run([sys.executable, "-"], script)
        if result.returncode or result.stdout != output:
            raise AssertionError((script, output, result))

    report = source("report.yu")
    original = report.replace(
        ' capture:\n    print "total,"\n    progress()\n    print "42"',
        '\n    progress()\n    "total,42"',
    )
    allowed = report.replace("progress: () -> _", "progress: () -> [out] _")
    generic = report.replace("() -> _) =", "() -> _): [] str =")
    if len({report, original, allowed, generic}) != 4:
        raise AssertionError("The report variants must be distinct")
    for program in (report, original, generic):
        check(program, "capture: any [out, 'r] -> ['r] str",
              "report: (() -> ['e] any) -> ['e] str",
              "build: () -> [out] str", output=separate)
    check(allowed, "report: (() -> ['e[out]] any) -> ['e] str",
          "build: () -> str", output=together)
    rejected(report.replace("build() =", "build(): [] str ="), "InconsistentTypes")
    check(allowed.replace("build() =", "build(): [] str ="),
          "build: () -> str", output=together)

    cell = source("cell.yu")
    check(cell, "write_cell: {amount: 'a} -> [out] () where 'a: Display",
          "cell: bool -> {amount: 'a} -> ('a | str)", "sample: bool -> int | str",
          output="42")
    rejected(cell.replace("sample known =", "sample(known): int ="), "str is not int")

    preview = source("preview.yu")
    after = preview.replace("amount: price::get()", "amount: n").replace(
        "    progress()", "    my n = price::get()\n    progress()"
    )
    for program, dots in [(preview, "."), (after, "..")]:
        check(program, "both: 'a [price, 'r] -> ['r] list 'a",
              "report: (() -> ['e] any) -> ['e, price] str",
              "preview: () -> [out] list str", output=dots + " | total,42\n | total,50\n")
    visit = source("return.yu")
    check(visit, "visit: int -> (int -> ['e] any) -> ['e] str",
          "export: int -> str", output="continue\ncancelled\n")
    check(visit.replace("check: int -> _", "check: int -> [_] _"),
          "export: int -> str", output="continue\ncontinue\n")
    print("Verified the Python and Yulang examples, including the two type errors.")

    # Report the preview observation separately. A fix should also pass.
    limit = source("limit.yu")
    check(limit.replace("{amount: 0}", "{amount: 0,}"), output="420")
    typed = run([YULANG, "check", "--types", "-"], limit)
    if typed.returncode:
        if "InconsistentTypes" not in typed.stderr and "type mismatch" not in typed.stderr:
            raise AssertionError(typed)
        print("limit.yu is now rejected. Revisit the note in the appendix.")
        return
    result = run([YULANG, "run", "-"], limit)
    if result.returncode == 0 and result.stdout == "420":
        print("limit.yu now prints 420. Revisit the note in the appendix.")
    elif (result.returncode, result.stdout, result.stderr.strip()) == (1, "42", "invalid code image"):
        print("Reproduced the preview limitation in limit.yu: invalid code image after 42.")
    else:
        raise AssertionError(result)


if __name__ == "__main__":
    main()
