"""Compare compiler and VM outputs across builds without taking timings."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from yumark_article_chapters import editor, fonts


def scripts(builds):
    root = Path("examples")
    examples = [root / "showcase.yu", *sorted(root.glob("[01]*.yu")),
                *sorted((root / "playground").glob("*.yu"))]
    assert len(examples) == 40

    def run(build, mode, path):
        result = subprocess.run([build / "yulang", *mode, path], capture_output=True,
                                stdin=subprocess.DEVNULL, timeout=15)
        assert result.returncode == 0, (path, mode, result.stderr)
        return result.stdout, result.stderr

    for path in examples:
        for mode in (["check", "--types-full"], ["run", "--host", "native", "--print-roots"]):
            assert run(builds[0], mode, path) == run(builds[1], mode, path), (path, mode)
    print("40 scripts: types, output and roots agree", flush=True)


def manuscripts(builds, folder):
    template = Path("notes/verification/yumark-math-script.yu").read_text()
    folder.mkdir()
    header, _ = template.split("\n...\n", 1)
    main = folder / "main.yu"
    row = "$$x^2+1$$\n\n"
    formula = header + "\n...\n" + row * 100
    edited = header + "\n...\n" + row * 50 + row.replace("x", "y") + row * 49
    compare(builds, main, main, formula, edited)
    for path in Path("examples/yumark_packages").glob("*.yu"):
        shutil.copyfile(path, folder / path.name)
    child = folder / "method.yu"
    source = child.read_text()
    compare(builds, main, child, source, source.replace("sqrt(3^2+4^2)", "sqrt(4^2+3^2)"))


def compare(builds, main, target, original, change):
    assert original != change
    pdf = main.with_suffix(".pdf")
    args = ["--map", "--flow", main, pdf, *fonts()]
    reference = []
    for version, build in enumerate(builds):
        target.write_text(original)
        with editor(build / "examples/math_pdf", args) as build_one:
            for i, text in enumerate((original, change, original)):
                target.write_text(text)
                pdf.unlink(missing_ok=True)
                reply = build_one()
                assert reply["ok"] and reply["reused"] == (i > 0), reply.get("error")
                result = pdf.read_bytes(), reply["map"]
                assert result[0].startswith(b"%PDF") and result[1]
                if version == 0:
                    reference.append(result)
                else:
                    assert result == reference[i], (target, i)
    assert reference[0][0] != reference[1][0] and reference[0] == reference[2]
    print(target.name, "PDF and source positions agree for original, edit and undo", flush=True)


if __name__ == "__main__":
    before, after = map(Path, sys.argv[1:])
    with tempfile.TemporaryDirectory() as tmp:
        scripts((before, after))
        manuscripts((before, after), Path(tmp) / "paper")
