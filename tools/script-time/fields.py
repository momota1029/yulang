"""Compare file ingestion with two VMs and both versions of the example 22 reader."""
import argparse
import json
import tempfile
import textwrap
from pathlib import Path

from compare import collect, compile_worker, summarize

EXAMPLES = Path(__file__).resolve().parents[2] / "examples"
READER = EXAMPLES / "22_variable_fit.yu"
CHECK = r"""
my ones = vec ((0..<17).fold [] (\xs _ -> xs + [1.0]))
my add (count, total, yes) (line: str) =
    if line == "": (count, total, yes)
    else:
        my (x,y,label) = read 17 line
        (count+1, total + dot ones (vec x) + y, yes+label)
say:std::io::file::fold_lines train (0,0.0,0) add
"""
CHUNKS = """
my $pos = 0
for _ in 0..:
    my (text, after) = std::io::file::read_chunk train $pos 65536
    if text == "": last
    &pos = after
say $pos
"""
LINES = """
my scan (n, chars) (s: str) = (n+1, chars+s.len)
say:std::io::file::fold_lines train (0,0) scan
"""


def fixtures(directory, previous=None, crlf=False):
    """Without a previous reader, isolate numeric fields on the current reader."""
    newline = "\r\n" if crlf else "\n"
    cases = []
    args = []

    def add(name, source, path, expected, arity=2):
        script = directory / f"{name}.yu"
        check = directory / f"{name}.txt"
        script.write_text(source)
        check.write_text(expected)
        cases.append(name)
        args.extend([script, path, check, str(arity)])

    # Exercise the actual reader without running any of the QR iterations.
    def body(source):
        return textwrap.dedent(source.split("my run_fit() =\n", 1)[-1].split("\nrun_fit()", 1)[0])

    current = body(READER.read_text())
    setup = current[:current.index("my test = path test_name")]
    readers = [("new", current)]
    if previous is not None:
        readers.insert(0, ("old", body(previous.read_text())))
    n = 8192
    for kind, fraction in [("decimal", ".125"), ("integer", "")]:
        path = directory / f"{kind}.csv"
        with path.open("w", newline=newline) as out:
            for i in range(n):
                fields = [f"{-i-1}{fraction}", *(f"{i+j}{fraction}" for j in range(2, 17)),
                          f"{-i-17}{fraction}", str(i % 2)]
                print(",".join(fields), file=out)
        if fraction and previous is not None:
            size = path.stat().st_size
            add("chunks", setup + CHUNKS, path, f"{size}\n")
            add("lines", setup + LINES, path, f"({n+1}, {size - (n if crlf else 0)})\n")
        # Include the intercept. Two negative terms and fifteen positive.
        total = 13*n*(n-1)//2 + 118*n + (13*n//8 if fraction else 0)
        for label, source in readers:
            reader = source[:source.index("my magnitude ")]
            if "my read " not in reader:
                reader += "my read width line = numbers line: columns width line\n"
            add(f"{kind}-{label}", reader + CHECK, path, f"({n}, {total}.0, {n//2})\n")

    if previous is None:
        return cases, args

    path = directory / "groups.csv"
    block = "".join(f"{i%1000},{i}{newline}" for i in range(10000)).encode()
    path.write_bytes(block * 100)
    expected = "".join(f"({i}, 500, {3500000+500*i})\n" for i in range(1000))
    add("groups", (EXAMPLES / "16_grouped_file.yu").read_text(), path,
        expected + "(500000, 3749750000)\n", 1)
    return cases, args


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("previous", type=Path, help="previous 22_variable_fit.yu")
    parser.add_argument("--cpu", type=int, default=8)
    parser.add_argument("--crlf", action="store_true", help="write all input files with CRLF")
    options = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        cases, args = fixtures(directory, options.previous, options.crlf)
        binaries = {}
        for name in ("baseline", "candidate"):
            binaries[name] = directory / name
            compile_worker(getattr(options, name), binaries[name], "fields.rs")
        records = collect(binaries, options.cpu, cases, 1, args)
    for record in records:
        print(json.dumps(record))
    summarize(records, cases)


if __name__ == "__main__":
    main()
