"""Check interleaved DataFrame runs and running statistics against pandas and R."""

import argparse
import csv
import io
import math
import subprocess
from pathlib import Path

from check_dataframe import run

# Parent id and state can each be absent. Include a return to an earlier
# state, consecutive gaps, a change of part and intervals of 30 and 31.
DATA = """id,part,minute,state,x
A,1,0,on,3
B,1,1,off,NA
NA,2,2,NA,4
A,1,3,on,NA
B,1,4,off,-2
A,2,5,on,5
NA,2,6,NA,NA
A,1,7,off,0
A,1,8,on,-2
B,1,9,NA,0
NA,1,10,on,-1
B,1,11,NA,6
A,1,38,on,1
A,1,69,on,9
NA,1,70,NA,NA
B,1,71,on,-7
B,1,72,on,NA
A,1,73,NA,NA
NA,2,74,NA,3
B,1,75,on,2
A,2,76,NA,NA
B,1,77,off,1
A,1,78,NA,4
A,1,79,off,2
"""

CASES = ("id", "state runs", "id runs", "id/part runs", "gap", "gap then state")


def source(data):
    return f"""use std::stats::dataframe::*
use std::stats::frame_groups::*
my raw = builtin::bytes_to_utf8_lossy {list(data.encode())}
my d = delimited_frame "," [str_type,int_type,int_type,str_type,int_type] raw
my x = d.ints 4
my by_id = d.grouped [0]
my gap = by_id.row_diff 1: d.ints 2
my visits = by_id.split_before: gap.matching: \\n -> n > 30
my emit (g:frame_groups) =
    my out = dataframe [
        int_column "code" g.codes,
        g.row_index.as_column "pos",
        g.reverse_index.as_column "rev",
        g.group_size.as_column "size",
        (g.running_count x).as_column "count",
        (g.running_sum x).as_column "total",
        (g.running_min x).as_column "lo",
        (g.running_max x).as_column "hi",
        (g.running_mean x).as_column "avg"]
    print: out.format_delimited ","
emit by_id
emit: d.runs [3]
emit: by_id.runs [3]
emit: (d.grouped [0,1]).runs [3]
emit visits
emit: visits.runs [3]
"""


def pandas_frames():
    import pandas as pd

    d = pd.read_csv(
        io.StringIO(DATA), dtype={"id": "string", "state": "string", "x": "Int64"}
    )

    def codes(*keys):
        return d.groupby(list(keys), sort=False, dropna=False).ngroup()

    def runs(parent):
        # Both missing states agree. A change in either direction is a boundary.
        states = d.state
        before = states.groupby(parent).shift()
        same = states.eq(before).fillna(False) | (states.isna() & before.isna())
        number = (~same).astype("int64").groupby(parent).cumsum()
        return codes(parent, number)

    by_id = codes(d.id)
    gap = d.minute.groupby(by_id).diff().gt(30)
    visits = codes(by_id, gap.groupby(by_id).cumsum())
    groups = [
        by_id,
        runs(pd.Series(0, index=d.index)),
        runs(by_id),
        runs(codes(d.id, d.part)),
        visits,
        runs(visits),
    ]
    out = io.StringIO()
    for code in groups:
        g = d.x.groupby(code, sort=False)
        df = pd.DataFrame(
            {
                "code": code,
                "pos": g.cumcount(),
                "rev": g.cumcount(ascending=False),
                "size": g.transform("size"),
                "count": d.x.notna().groupby(code).cumsum(),
                "total": g.cumsum(),
                "lo": g.cummin(),
                "hi": g.cummax(),
                "avg": g.transform(lambda x: x.expanding().mean().where(x.notna())),
            }
        )
        df.to_csv(out, index=False)
    return out.getvalue()


def data_table_frames():
    script = """library(data.table)
setDTthreads(1L)
d <- as.data.table(read.csv(file("stdin"), na.strings="NA"))
d[, whole := rleid(state)]
d[, local := rleid(state), by=id]
d[, parts := rleid(state), by=.(id, part)]
d[, visit := cumsum(c(FALSE, diff(minute) > 30)), by=id]
d[, nested := rleid(state), by=.(id, visit)]
for (keys in list("id", "whole", c("id","local"), c("id","part","parts"),
                  c("id","visit"), c("id","visit","nested"))) {
    z <- copy(d)
    z[, code := .GRP - 1L, by=keys]
    z[, c("pos", "rev", "size", "count", "total", "lo", "hi", "avg") := {
        seen <- !is.na(x)
        n <- cumsum(seen)
        total <- cumsum(ifelse(seen, x, 0L))
        lo <- cummin(ifelse(seen, x, Inf))
        hi <- cummax(ifelse(seen, x, -Inf))
        list(seq_len(.N)-1L, .N-seq_len(.N), .N, n,
             ifelse(seen, total, NA), ifelse(seen, lo, NA), ifelse(seen, hi, NA),
             ifelse(seen, total/n, NA))
    }, by=code]
    write.csv(z[, .(code, pos, rev, size, count, total, lo, hi, avg)],
              na="", row.names=FALSE)
}"""
    return subprocess.check_output(
        ["Rscript", "--vanilla", "-e", script], input=DATA, text=True, timeout=60
    )


def rows(text):
    stream = csv.reader(io.StringIO(text), strict=True)
    n = len(DATA.splitlines()) - 1
    for label in CASES:
        header = next(stream)
        if header != "code pos rev size count total lo hi avg".split():
            raise AssertionError(f"{label}: unexpected columns {header}")
        for i in range(n):
            row = next(stream)
            if len(row) != len(header):
                raise AssertionError(f"{label} row {i}: wrong field count {row}")
            yield label, i, row
    if next(stream, None) is not None:
        raise AssertionError("unexpected trailing output")


def verify(binary, write_yu=None):
    actual = list(rows(run(binary, source(DATA), write_yu, "dataframe_runs.yu")))
    for name, reference in [("pandas", pandas_frames), ("data.table", data_table_frames)]:
        for (case, i, got), (_, _, want) in zip(actual, rows(reference()), strict=True):
            # write.csv can round a repeating decimal. All other fields are exact.
            avg_ok = got[-1] == want[-1] or (
                got[-1] and want[-1] and math.isclose(float(got[-1]), float(want[-1]), rel_tol=1e-13)
            )
            if got[:-1] != want[:-1] or not avg_ok:
                raise AssertionError(f"{name}, {case}, row {i}: expected {want}, got {got}")
        print(f"{name}: {len(actual)} rows across {len(CASES)} groupings passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    verify(args.binary.resolve(), args.write_yu)
