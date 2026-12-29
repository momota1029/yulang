"""Check one four-page article against each archived typesetter."""
import csv
import os
from pathlib import Path
import subprocess
import sys

measure = Path(__file__).resolve().parents[1] / "2026-12-30-resolve-waves/measure.py"
source = "lib/std/yumark/typeset.yu"
sections = ("my math_parts", "my write_outline", "my article", "my latex_rows", "our grid_output")


def run(folder, fixture, before, instrumented, reference):
    folder.mkdir()
    for key in ("book", "article", "labels"):
        trial = folder / key
        module = trial / "src" / source
        module.parent.mkdir(parents=True)
        module.write_bytes((reference / key / source).read_bytes())
        args = [sys.executable, "-B", measure, trial / "logs", fixture, trial / "src",
                before, instrumented, "paper", "1"]
        with (trial / "phases.csv").open("wb") as result:
            subprocess.run(args, stdout=result, check=True, timeout=180,
                           env=dict(os.environ, PROBE_TYPESET=str(module)))


def summarize(folders):
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow("version section calls dots pending_calls digest".split())
    digests = set()
    for key, trial in zip(("book", "article", "labels"), folders, strict=True):
        text = (trial / "src" / source).read_text()
        with (trial / "logs/detail.csv").open() as fp:
            details = list(csv.DictReader(fp))
        with (trial / "phases.csv").open() as fp:
            phase, = (r for r in csv.DictReader(fp) if r["phase"] == "probe")
        digest = phase["digest"]
        digests.add(digest)
        out.writerow([key, "all", phase["calls"], "", "", digest])
        for section in sections:
            line = text[:text.index(section + "(")].count("\n") + 1
            rows = [x for x in details if x["file"] == source and int(x["line"]) == line
                    and x["phase"] == "probe"]
            assert rows and all(int(x["calls"]) == 1 for x in rows), section
            rows.sort(key=lambda r: -int(r["dots"]))
            out.writerow([key, section.split()[1], len(rows), *( "/".join(r[k] for r in rows)
                          for k in ("dots", "pending_calls")), digest])
    assert len(digests) == 1


if __name__ == "__main__":
    paths = [Path(p).resolve() for p in sys.argv[1:]]
    if len(paths) == 5:
        run(*paths)
        paths = [paths[0] / name for name in ("book", "article", "labels")]
    summarize(paths)
