"""Single-threaded Polars and DuckDB equivalents of examples/16_grouped_file.yu."""

import sys


def polars(path):
    import polars as pl

    rows = pl.read_csv(
        path, has_header=False, quote_char=None,
        schema={"k": pl.Int64, "v": pl.Int64},
    )
    return (
        rows.filter(pl.col("v") >= 5000)
        .group_by("k")
        .agg(pl.len(), pl.col("v").sum())
        .sort("k")
        .iter_rows()
    )


def duckdb(path):
    import duckdb

    with duckdb.connect(config={"threads": 1}) as db:
        return db.execute(
            """
            SELECT k, count(*), sum(v)
            FROM read_csv(?, columns={'k': 'BIGINT', 'v': 'BIGINT'}, delim=',',
                          quote='', header=false, auto_detect=false, parallel=false)
            WHERE v >= 5000
            GROUP BY k ORDER BY k
            """,
            [path],
        ).fetchall()


def grouped(engine, source, out):
    groups = {"polars": polars, "duckdb": duckdb}[engine](source)
    count = total = 0
    for k, n, s in groups:
        print((k, n, s), file=out)
        count += n
        total += s
    print((count, total), file=out)


def resident(engine, source, expected, check):
    import io
    import json
    from time import perf_counter_ns, process_time_ns

    with open(expected, "rb") as f:
        wanted = f.read()
    for sample in range(1 if check else 4):
        if not check:
            wall, cpu = perf_counter_ns(), process_time_ns()
        out = io.StringIO()
        grouped(engine, source, out)
        actual = out.getvalue().encode()
        if not check:
            cpu, wall = process_time_ns() - cpu, perf_counter_ns() - wall
        if actual != wanted:
            raise ValueError(f"{engine} output mismatch in sample {sample}")
        result = dict(checked=True) if check else dict(wall_ns=wall, cpu_ns=cpu)
        print(json.dumps(dict(name=engine, sample=sample, **result)), flush=True)


if __name__ == "__main__":
    _, engine, source, *args = sys.argv
    if not args:
        grouped(engine, source, sys.stdout)
    elif len(args) >= 2 and args[0] == "--resident" and args[2:] in ([], ["--check"]):
        resident(engine, source, args[1], len(args) == 3)
    else:
        raise SystemExit("expected --resident EXPECTED [--check]")
