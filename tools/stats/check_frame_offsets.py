"""Optional check of row offsets against pandas and R's data.table."""

import argparse
import csv
import io
import subprocess
from pathlib import Path

from check_dataframe import DISTANCES, run

# Include interleaved groups, a missing key, both kinds of missing payload
# and a repeated value. Every implementation reads the same CSV.
DATA = """key,part,x,state
A,1,0,on
B,1,2,off
NA,2,3,on
A,1,5,on
B,2,-1,on
A,2,4,on
B,1,NA,NA
NA,2,0,off
A,1,5,NA
B,1,-1,off
A,2,7,off
A,1,8,off
"""


def source(data):
    return f"""use std::stats::dataframe::*
use std::stats::frame_groups::*
my csv = builtin::bytes_to_utf8_lossy {list(data.encode())}
my d = delimited_frame "," [str_type,int_type,int_type,str_type] csv
my x = d.ints 2
my s = d.strings 3
my emit earlier later delta change =
    my out = dataframe [earlier.as_column "prev",later.as_column "after",
        delta.as_column "delta",change.as_column "changed"]
    print: out.format_delimited ","
my compare distances =
    for k in distances:
        my previous = x.lag k
        my following = x.lead k
        my difference = x.row_diff k
        emit previous following difference: s.changed k
        for keys in [[0],[0,1]]:
            my g = d.grouped keys
            my before = g.lag k x
            my after = g.lead k x
            my delta = g.row_diff k x
            emit before after delta: g.changed k s
compare {DISTANCES}
"""


def pandas_offsets():
    import pandas as pd

    types = {"key": "string", "part": "Int64", "x": "Int64", "state": "string"}
    d = pd.read_csv(io.StringIO(DATA), dtype=types)
    out = io.StringIO()
    for k in DISTANCES:
        for keys in ([], ["key"], ["key", "part"]):
            g = d.groupby(keys, sort=False, dropna=False) if keys else d
            table = pd.DataFrame(
                {
                    "prev": g.x.shift(k),
                    "after": g.x.shift(-k),
                    "delta": g.x.diff(k),
                    "changed": d.state.ne(g.state.shift(k)),
                }
            )
            table.to_csv(out, index=False)
    return out.getvalue()


def data_table_offsets():
    # Assignment with := keeps interleaved rows in their original positions.
    script = """library(data.table)
setDTthreads(1L)
d <- as.data.table(read.csv(file("stdin"), na.strings="NA"))
for (k in as.integer(commandArgs(trailingOnly=TRUE))) {
    for (keys in list(character(), "key", c("key", "part"))) {
        z <- copy(d)
        z[, c("prev", "after", "delta", "changed") := .(
            shift(x, k), shift(x, k, type="lead"), x - shift(x, k),
            state != shift(state, k)), by=keys]
        write.csv(z[, .(prev, after, delta, changed)], na="", row.names=FALSE)
    }
}"""
    return subprocess.check_output(
        ["Rscript", "--vanilla", "-e", script, *map(str, DISTANCES)],
        input=DATA,
        text=True,
        timeout=60,
    )


def rows(text):
    for prev, after, delta, changed in csv.reader(io.StringIO(text), strict=True):
        yield prev, after, delta, changed.lower()


def verify(binary, write_yu):
    plain = run(binary, source(DATA), write_yu, "dataframe_offsets.yu")
    # Quoted fields go through the full CSV reader. Both inputs must give
    # exactly the same ordering, missing cells and serialized results.
    quoted = io.StringIO(newline="")
    writer = csv.writer(quoted, quoting=csv.QUOTE_ALL)
    writer.writerows(csv.reader(io.StringIO(DATA)))
    other = run(binary, source(quoted.getvalue()), write_yu, "dataframe_offsets_quoted.yu")
    if plain != other:
        raise AssertionError("row offsets changed with CSV quoting")
    actual = list(rows(plain))
    n = sum(prev != "prev" for prev, *_ in actual)
    for name, reference in [("pandas", pandas_offsets), ("data.table", data_table_offsets)]:
        expected = rows(reference())
        for i, (got, wanted) in enumerate(zip(actual, expected, strict=True), 1):
            if got != wanted:
                raise AssertionError(f"{name}, record {i}: expected {wanted}, got {got}")
        print(f"{name}: {n} data rows matched")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    verify(args.binary.resolve(), args.write_yu)
