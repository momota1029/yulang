#!/usr/bin/env python3
"""Compare HDF5 rectangles, keyed text and held-out PCA scores on synthetic readings."""

import argparse
import csv
import io
import json
import subprocess
import sys
import tempfile
from functools import partial
from pathlib import Path

import h5py
import numpy as np
from hdf5_io import from_text, to_text
from hdf5_sparse import from_mtx, to_mtx

HERE = Path(__file__).resolve().parent
EXAMPLE = HERE.parents[1] / "examples/bioc/files/score_csv.yu"
TRAIN = np.array([[42, 42, 42, 42], [9, 11, 10, 10], [0, 0, -2, 2], [-2, -2, 2, 2], [-5, 5, 0, 0]])
FUTURE = np.array([[2, 0], [0, 1], [2, 4], [1, -2], [12, 10]])
CHANNELS = ["ref", "level", "気圧", "drift,1", 'offset"x']
SITES = ["north", "south", "east", "west"]
NEW_CHANNELS = ["drift,1", 'offset"x', "extra", "気圧", "level"]
NEW_SITES = ["海岸", "plain"]


def run(*args, stdin=None, error=None):
    p = subprocess.run(args, input=stdin, capture_output=True, timeout=120, check=False)
    msg = p.stderr.decode("utf-8", "replace")
    if error is not None:
        if p.returncode == 0 or error not in msg or "Traceback" in msg:
            raise AssertionError((args, msg[:500]))
    elif p.returncode:
        raise AssertionError((args, msg[:500]))
    return p.stdout


def equal_table(text, rows, cols, values, tsv=False, approx=False):
    stream = io.StringIO(text.decode("utf-8"), newline="")
    table = list(csv.reader(stream, delimiter="\t" if tsv else ",", strict=True))
    assert table[0] == ["", *cols] and [r[0] for r in table[1:]] == rows
    actual = np.asarray([r[1:] for r in table[1:]], dtype=float).reshape(len(rows), len(cols))
    if approx:
        np.testing.assert_allclose(actual, values, rtol=0, atol=1e-12)
    else:
        np.testing.assert_array_equal(actual.view("u8"), np.asarray(values, dtype=float).view("u8"))


def sample(path, rows, cols, values):
    # External names and orientation, with no dependency on the adapter's writer.
    with h5py.File(path, "w") as handle:
        handle.create_dataset("raw/values", data=values.T, chunks=True, compression="gzip")
        handle.create_dataset("ids/sites", data=cols, dtype=h5py.string_dtype("utf-8"))
        handle.create_dataset("ids/channels", data=rows, dtype=h5py.string_dtype("utf-8"))


def projected():
    x = TRAIN[1:].T
    query = FUTURE[[NEW_CHANNELS.index(key) for key in CHANNELS[1:]]].T
    _, _, v = np.linalg.svd(x - x.mean(axis=0), full_matrices=False)
    axes = v[:2].T
    axes *= np.sign(axes[np.argmax(abs(axes), axis=0), np.arange(2)])
    return (query - x.mean(axis=0)) @ axes


def distinct_cells(root, rscript, convert):
    opts = ["--distinguish-missing", "--block-rows", "1", "--hdf5array"]
    path = root / "special-r.h5"
    if rscript:
        data = convert("to-text", root / "missing-r.h5", "-", "--dataset", "measurements", *opts)
        assert list(csv.reader(io.StringIO(data.decode())))[2] == ["b", "NA", "4.0"]
    else:
        rows = b",x,y,z\nNA,,0,1\nNaN,NaN,-0.0,2\n"
        convert("from-text", "-", path, "--dataset", "measurements", *opts, stdin=rows)
        with h5py.File(root / "quiet.h5", "w") as handle:
            bits = [[0x7ff80000000007a2, 0x7ff80000000007a3, 0xfff80000000007a2]]
            handle["matrix"] = np.array(bits, dtype="u8").view("f8")
        data = convert("to-text", root / "quiet.h5", "-", "--distinguish-missing")
        assert list(csv.reader(io.StringIO(data.decode())))[1] == ["0", "NA", "NaN", "NA"]
    data = convert("to-text", path, "-", "--dataset", "measurements", *opts)
    assert list(csv.reader(io.StringIO(data.decode()))) == [
        ["", "x", "y", "z"], ["NA", "NA", "0.0", "1.0"], ["NaN", "NaN", "-0.0", "2.0"]
    ]
    restored = root / "special-back.h5"
    convert("from-text", "-", restored, *opts, stdin=data)
    with h5py.File(restored) as h:
        x = h["matrix"][...].T
        assert x[0, 0].view("u8") == 0x7ff00000000007a2 and np.isnan(x[1, 0])
        assert x[0, 0].view("u8") != x[1, 0].view("u8") and np.signbit(x[1, 1])
    print("R NA and NaN retained separately, including labels and negative zero")


def masked_tables(cli, root, rscript, convert):
    distinct_cells(root, rscript, convert)
    layout = ["--hdf5array"] if rscript else []
    opts = ["--allow-missing", "--block-rows", "1", *layout]
    if rscript:
        source = root / "gaps-r.h5"
        data = convert("to-text", root / "missing-r.h5", "-", "--dataset", "measurements", *opts)
        rows = list(csv.reader(io.StringIO(data.decode())))
        assert rows == [["", "x", "y"], ["a", "1.0", "3.0"], ["b", "", "4.0"]], rows
        convert("to-text", root / "missing-id-r.h5", "-", "--dataset", "measurements", *opts,
                error="missing identifier")
    else:
        source = root / "gaps.h5"
        records = ',x,風,z\n"北,一",0,NA,4\n東,,0,\n"南\n2",NA,,NA\n下,-0.0,6,3\n'
        convert("from-text", "-", source, "--dataset", "measurements", *opts, stdin=records.encode())
        with h5py.File(root / "extra.h5", "w") as h:
            h["plain"] = np.array([[-2**31]], dtype="i4")
            h["infinite"] = [[np.inf]]
        v = convert("to-text", root / "extra.h5", "-", "--dataset", "plain", *opts)
        equal_table(v, ["0"], ["0"], np.array([[-(2.0**31)]]))
        convert("to-text", root / "extra.h5", "-", "--dataset", "infinite", *opts, error="nonfinite")
    convert("to-text", source, "-", "--dataset", "measurements", *layout, error="nonfinite")
    csv_path = root / "masked.csv"
    convert("to-text", source, csv_path, "--dataset", "measurements", *opts)
    output = run(cli, "run", EXAMPLE.with_name("masked_tsv.yu"), "--", csv_path)
    table = list(csv.reader(io.StringIO(output.decode()), delimiter="\t"))
    assert table[0] == ["", "x", "風", "z"]
    assert [r[0] for r in table[1:]] == ["北,一", "東", "南\n2", "下"]
    target = root / "masked-back.h5"
    convert("from-text", "-", target, "--tsv", *opts, stdin=output)
    expected = np.array([[0, np.nan, 4], [np.nan, 0, np.nan], [np.nan]*3, [-0.0, 6, 3]])
    with h5py.File(target, "r") as h:
        x = h["matrix"][...]
        if rscript:
            x = x.T
        np.testing.assert_array_equal(x, expected)
        assert np.signbit(x[3, 0]) and not np.signbit(x[0, 0])
    print("Masked HDF5 → CSV → Yulang → TSV → HDF5 preserved IDs, signed zeros and missing positions")


def nearest_sites(cli, root, convert):
    """Independently align, impute, project and search an incomplete table."""
    rng = np.random.default_rng(24122026)
    train = rng.integers(-15, 16, size=(19, 4)).astype(float)
    train[::4, 0] = np.nan
    train[1::3, 2] = np.nan
    train[5] = np.nan
    new = rng.integers(-12, 13, size=(7, 4)).astype(float)
    new[::3, 3] = np.nan
    new[2] = np.nan
    new[4] = train[1]
    labels = ['風,速', 'x', 'level', 'y']
    ids = [f"地点 {i}" for i in range(len(new))]
    ids[2] = 'no "data"\n2'
    extra = np.full(len(new), 500.0)
    order = [3, 1, 0, 2]

    def write_table(stem, row_ids, cols, values, tsv):
        text = io.StringIO()
        writer = csv.writer(text)
        writer.writerow(['site', *cols])
        for name, row in zip(row_ids, values, strict=True):
            writer.writerow([name, *('NA' if np.isnan(v) else v for v in row)])
        path = root / (stem + ".h5")
        table = root / (stem + (".tsv" if tsv else ".csv"))
        opts = ["--hdf5array", "--allow-missing", "--block-rows", "3"]
        convert("from-text", "-", path, *opts, stdin=text.getvalue().encode())
        convert("to-text", path, table, *opts, *(["--tsv"] if tsv else []))
        return table

    x = write_table("reference", [str(i) for i in range(len(train))], labels, train, False)
    q = write_table("unseen", ids, ["extra", *(labels[i] for i in order)],
                    np.column_stack([extra, new[:, order]]), True)
    example = EXAMPLE.with_name("nearest_sites.yu")
    report = run(cli, "run", example, "--", x, q)
    result = root / "distances.h5"
    convert("from-text", "-", result, "--hdf5array", "--allow-missing", stdin=report)
    table = convert("to-text", result, "-", "--hdf5array", "--allow-missing")
    rows = list(csv.reader(io.StringIO(table.decode(), newline=""), strict=True))
    assert rows[0] == ["", "observed", "distance"]
    assert [row[0] for row in rows[1:]] == ids
    nobs = np.isfinite(new).sum(axis=1)
    np.testing.assert_array_equal([float(row[1]) for row in rows[1:]], nobs)
    assert [row[2] == "" for row in rows[1:]] == list(nobs == 0)

    train = train[np.isfinite(train).any(axis=1)]
    means = np.nanmean(train, axis=0)
    ref = np.where(np.isnan(train), means, train)
    queries = np.where(np.isnan(new), means, new)[nobs > 0]
    axes = np.linalg.svd(ref - ref.mean(axis=0), full_matrices=False)[2][:2]
    differences = (queries[:, None, :] - ref) @ axes.T
    distances = np.linalg.norm(differences, axis=2).min(axis=1)
    np.testing.assert_allclose([float(row[2]) for row in rows[1:] if row[2]], distances,
                               rtol=2e-10, atol=2e-12)
    q.write_text("site\tx\ty\tlevel\nA\t1\t2\t3\n", encoding="utf-8")
    run(cli, "run", example, "--", x, q, error="missing a reference column")
    print("Masked tables through HDF5, PCA and KD search matched NumPy, including empty sites")


def direct_blocks(cli, root, rscript, convert):
    # Exercise the host without using text in the copy. Only the independent
    # check of the resulting file invokes the converter.
    example = EXAMPLE.parents[1] / "hdf5/copy_blocks.yu"
    target = root / "host-copy.h5"
    command = [cli, "run", example, "--", root / "special-r.h5", target]
    assert run(*command) == b"(4, 1, 1)\n"
    run(*command, error="already exists")
    data = convert("to-text", target, "-", "--hdf5array", "--distinguish-missing")
    assert list(csv.reader(io.StringIO(data.decode()))) == [
        ["", "x", "y", "z"], ["NA", "NA", "0.0", "1.0"], ["NaN", "NaN", "-0.0", "2.0"]
    ]
    if rscript:
        run(rscript, "--vanilla", HERE / "reference_hdf5.R", root, "host")
        n = run(cli, "run", example, "--", root / "missing-r.h5", root / "host-int.h5")
        assert n == b"(3, 1, 0)\n"
        run(cli, "run", example, "--", root / "missing-id-r.h5", root / "bad-labels.h5",
            error="missing identifier")
        assert not (root / "bad-labels.h5").exists()
    else:
        values = np.arange(15, dtype="f8").reshape(5, 3)
        source = root / "unnamed.h5"
        with h5py.File(source, "w") as f:
            f.create_dataset("measurements", data=values.T, compression="gzip")
        dest = root / "copied.h5"
        assert run(cli, "run", example, "--", source, dest) == b"(15, 0, 0)\n"
        equal_table(convert("to-text", dest, "-", "--hdf5array"), list("01234"), list("012"), values)
        # A failure on the short last block must discard earlier staged rows.
        with h5py.File(source, "r+") as f:
            f["measurements"][-1, -1] = np.inf
        before = set(root.iterdir())
        run(cli, "run", example, "--", source, root / "partial.h5", error="nonfinite")
        assert set(root.iterdir()) == before
    print("Native HDF5 blocks matched IDs, values and missing categories with explicit save")


def direct_projection(cli, root, rscript, convert):
    program = EXAMPLE.parents[1] / "hdf5/score_hdf5.yu"
    train, future = root / "train-r.h5", root / "future-r.h5"
    if not rscript:
        opts = ["--hdf5array", "--dataset", "/measurements"]
        convert("from-text", root / "train.csv", train, *opts)
        convert("from-text", root / "future.tsv", future, *opts, "--tsv")
        # A column belonging to an unused feature is never requested.
        with h5py.File(future, "r+") as h:
            h["measurements"][:, NEW_CHANNELS.index("extra")] = np.nan
    output = root / "host-scores.h5"
    run(cli, "run", program, "--", train, future, output)
    equal_table(convert("to-text", output, "-", "--hdf5array"), NEW_SITES,
                ["PC1", "PC2"], projected(), approx=True)
    if not rscript:
        with h5py.File(future, "r+") as h:
            h["measurements"][0, NEW_CHANNELS.index("level")] = np.nan
        other = root / "unsaved-scores.h5"
        run(cli, "run", program, "--", train, future, other, error="incomplete HDF5")
        assert not other.exists()
    print("HDF5 PCAtools projections matched both retained features and held-out sample labels")


def projection(cli, root, rscript, convert, host):
    if rscript:
        ref = [rscript, "--vanilla", HERE / "reference_hdf5.R", root]
        run(*ref, "write")
        opts = ["--dataset", "measurements", "--hdf5array"]
        suffix = "-r"
        for name, error in [("missing-r", "missing R integer"), ("missing-id-r", "missing identifier")]:
            output = root / "missing.csv"
            convert("to-text", root / f"{name}.h5", output, *opts, "--block-rows", "1", error=error)
            assert not output.exists()
    else:
        sample(root / "train.h5", CHANNELS, SITES, TRAIN)
        sample(root / "future.h5", NEW_CHANNELS, NEW_SITES, FUTURE)
        opts = [
            "--dataset",
            "/raw/values",
            "--row-ids",
            "ids/sites",
            "--col-ids",
            "ids/channels",
            "--transpose",
        ]
        suffix = ""
    masked_tables(cli, root, rscript, convert)
    if host:
        direct_blocks(cli, root, rscript, convert)
    train, future = root / "train.csv", root / "future.tsv"
    convert("to-text", root / f"train{suffix}.h5", train, *opts, "--block-rows", "2")
    convert("to-text", root / f"future{suffix}.h5", future, *opts, "--tsv", "--block-rows", "1")
    equal_table(train.read_bytes(), CHANNELS, SITES, TRAIN)
    equal_table(future.read_bytes(), NEW_CHANNELS, NEW_SITES, FUTURE, tsv=True)
    output = run(cli, "run", EXAMPLE, "--", train, future)
    equal_table(output, NEW_SITES, ["PC1", "PC2"], projected(), approx=True)
    scores = root / f"scores{suffix}.h5"
    layout = ["--hdf5array"] if rscript else []
    convert("from-text", "-", scores, "--block-rows", "1", *layout, stdin=output)
    restored = convert("to-text", scores, "-", *layout)
    equal_table(restored, NEW_SITES, ["PC1", "PC2"], projected(), approx=True)
    if host:
        direct_projection(cli, root, rscript, convert)
    if rscript:
        convert("from-text", train, root / "train-back.h5", "--dataset", "/data/sites", *layout)
        # A literal "NA" is a valid label, unlike rhdf5's marked missing ID.
        convert(
            "from-text",
            "-",
            root / "labels-r.h5",
            *layout,
            stdin=',NA,港\nNA,1,-0.0\n"next\nrow",3,4\n'.encode(),
        )
        print(run(*ref, "read-host" if host else "read").decode().strip())
    print(f"{'HDF5Array' if rscript else 'h5py'} → Yulang → HDF5 scores matched NumPy SVD")


def rectangles(root, native):
    values = np.arange(45, dtype=float).reshape(5, 9)
    values[2, 3] = np.nextafter(0.0, 1.0)
    values[3, 4] = -0.0
    values[3, 5] = np.finfo(np.float64).max
    rows = ["a", "comma,", 'q""', "x\r\ny", "e"]
    cols = ["\t", "b", "c", "d", "e", "f", "g", "h", "i"]
    text = io.StringIO(newline="")
    writer = csv.writer(text)
    writer.writerow(["key", *cols])
    for name, row in zip(rows, values, strict=True):
        writer.writerow([name, *row.tolist()])

    for layout in [False, True]:
        source = root / f"array-{layout}.h5"
        options = ["--hdf5array"] if layout else []
        expected = values.T if layout else values
        if native:
            dest = root / f"native-{layout}.h5"
            native("from-text", "-", dest, "--block-rows", "3", *options, stdin=text.getvalue().encode())
            with h5py.File(dest, "r") as handle:
                data = handle["matrix"]
                np.testing.assert_array_equal(data[...].view("u8"), expected.view("u8"))
                buf = io.StringIO(newline="")
                to_text(data, buf, hdf5array=layout)
                equal_table(buf.getvalue().encode(), rows, cols, values)
        with h5py.File(source, "w") as handle:
            from_text(io.StringIO(text.getvalue(), newline=""), handle, hdf5array=layout, block_rows=3)
        with h5py.File(source, "r") as handle:
            data = handle["matrix"]
            np.testing.assert_array_equal(data[...].view("u8"), expected.view("u8"))
            for transposed in [False, True]:
                x, r, c = (values.T, cols, rows) if transposed else (values, rows, cols)
                for bounds in [(0, len(r), 0, len(c)), (1, len(r) - 1, 2, len(c)), (0, 0, 1, 3)]:
                    a, b, j, k = bounds
                    for size in (1, 3, 64):
                        buf = io.StringIO(newline="")
                        to_text(
                            data,
                            buf,
                            rows=(a, b),
                            cols=(j, k),
                            block_rows=size,
                            transpose=transposed,
                            hdf5array=layout,
                            tsv=True,
                        )
                        equal_table(buf.getvalue().encode(), r[a:b], c[j:k], x[a:b, j:k], tsv=True)
                        if native:
                            flags = [*options, "--tsv"] + (["--transpose"] if transposed else [])
                            result = native(
                                "to-text", source, "-", *flags, "--block-rows", str(size),
                                "--rows", str(a), str(b), "--cols", str(j), str(k),
                            )
                            equal_table(result, r[a:b], c[j:k], x[a:b, j:k], tsv=True)

    with h5py.File(root / "region.h5", "w") as handle:
        # Only the requested rectangle is finite. Record the exact numeric
        # slices as well, so a read of the full matrix cannot pass by accident.
        data = handle.create_dataset(
            "matrix", shape=(4700, 6300), dtype="f8", chunks=(5, 9), fillvalue=np.nan
        )
        data[3200:3205, 6000:6009] = values

        class Region:
            def __init__(self):
                self.reads = []

            def __getattr__(self, key):
                return getattr(data, key)

            def __getitem__(self, index):
                self.reads.append(index)
                return data[index]

        region = Region()
        buf = io.StringIO(newline="")
        to_text(region, buf, rows=(6000, 6009), cols=(3200, 3205), transpose=True, block_rows=4)
        equal_table(
            buf.getvalue().encode(),
            list(map(str, range(6000, 6009))),
            list(map(str, range(3200, 3205))),
            values.T,
        )
        assert region.reads == [
            (slice(3200, 3205), slice(a, b)) for a, b in [(6000, 6004), (6004, 6008), (6008, 6009)]
        ]
    print(
        "36 oriented rectangles and a three-slice read matched, including negative zero and binary64 limits"
    )


def rejects(reason, action, *args, **options):
    try:
        action(*args, **options)
    except (ValueError, csv.Error) as exc:
        if reason not in str(exc):
            raise
    else:
        raise AssertionError(f"expected {reason}")


def rejection(root, convert):
    empty = root / "empty.h5"
    convert("from-text", "-", empty, stdin=b"\xef\xbb\xbfkey,x,y\n")
    equal_table(convert("to-text", empty, "-"), [], ["x", "y"], np.empty((0, 2)))
    with h5py.File(root / "inputs.h5", "w") as handle:
        data = handle.create_dataset("m", data=np.eye(2))
        for label, names in [("dup", ["a", "a"]), ("wrong", ["x"]), ("blank", ["a", ""])]:
            handle.create_dataset(label, data=names, dtype=h5py.string_dtype("utf-8"))
        for options, reason in [
            ({"rows": (-1, 0)}, "interval"),
            ({"cols": (2, 3)}, "interval"),
            ({"cols": (0, 0)}, "no file columns"),
            ({"block_rows": 0}, "positive"),
            ({"row_ids": "dup"}, "duplicate"),
            ({"col_ids": "wrong"}, "2 strings"),
            ({"row_ids": "blank"}, "nonempty"),
        ]:
            rejects(reason, to_text, data, io.StringIO(), **options)
        for i, (sample, reason) in enumerate(
            [
                ([1], "two-dimensional"),
                ([[1j]], "real or integer"),
                ([[True]], "real or integer"),
                ([[float("inf")]], "nonfinite"),
                ([[np.nan]], "nonfinite"),
                ([[2**53 + 1]], "exactly"),
                ([[-(2**53 + 1)]], "exactly"),
                (np.array([[2**64 - 1]], dtype="u8"), "exactly"),
            ]
        ):
            bad = handle.create_dataset(f"bad{i}", data=sample)
            rejects(reason, to_text, bad, io.StringIO())

    with h5py.File(root / "invalid.h5", "w") as handle:
        for i, (text, reason) in enumerate(
            [
                ("key", "numeric column"),
                (",x,y\nr,1", "field count"),
                (",x,x\n", "duplicate"),
                (",y\nr,1\nr,2", "duplicate"),
                (",x\n,1", "nonempty"),
                (",x\nr,1_2", "decimal"),
                (",x\nr,1e999", "nonfinite"),
                (",x\nr,9007199254740993", "exactly"),
                (",x\nr,NA", "decimal"),
                (",x\nr,\n", "decimal"),
                (',x\n"r,1', "end of data"),
            ]
        ):
            rejects(reason, from_text, io.StringIO(text), handle, dataset=f"bad{i}")

    target = root / "output.h5"
    convert("from-text", "-", target, "--block-rows", "1", stdin=b",a\nr,0\ns,NaN\n", error="record 2")
    assert not target.exists()
    target.write_bytes(b"original")
    convert("from-text", "-", target, stdin=b",x\nr,2", error="already exists")
    assert target.read_bytes() == b"original"
    convert(
        "to-text",
        root / "region.h5",
        root / "output.csv",
        "--rows",
        "3200",
        "3206",
        "--cols",
        "6000",
        "6009",
        "--block-rows",
        "1",
        error="nonfinite",
    )
    assert not (root / "output.csv").exists()
    print(
        "Empty tables, invalid data, coordinates and IDs, late failures and existing destinations checked"
    )


def multiline(cli, root, convert):
    ids = ["a,\n", '"q\r\n' + "港" * 21848, "last"]
    cols = ["c1", "more\r\nthan", "tab\t", 'quoted"', "end"]
    values = np.tile([0.1, -0.0, np.nextafter(0.0, 1.0), np.finfo(float).max, 1.0 + 2**-52], (3, 1))
    sample(root / "large.h5", ids, cols, values)
    path = root / "large.csv"
    convert(
        "to-text",
        root / "large.h5",
        path,
        "--dataset",
        "raw/values",
        "--row-ids",
        "ids/sites",
        "--col-ids",
        "ids/channels",
        "--transpose",
    )
    program = root / "copy.yu"
    program.write_text(
        r"""use std::bioc::files::*
use std::bioc::exchange::*
use std::bioc::delayed::*
my files = args::get()
my path = std::text::path::of_bytes: std::text::str::to_bytes files[0]
my add (ids,rows) i id row = (ids+[id],rows+[row])
my out = fold_feature_rows 0 ([],[]) add (csv_matrix(path))
my emit (ids,rows) = print_tsv(block_size=2,ids,out.names,delayed_rows rows)
emit out.state
""",
        encoding="utf-8",
    )
    text = run(cli, "run", program, "--", path)
    equal_table(text, ids, cols, values, tsv=True)
    convert("from-text", "-", root / "copy.h5", "--tsv", "--block-rows", "2", stdin=text)
    equal_table(convert("to-text", root / "copy.h5", "-"), ids, cols, values)
    print("HDF5 → CSV → Yulang → TSV → HDF5 matched all bits and identifiers beyond 64 KiB")


def compressed(group, values, order, convention):
    scan = values.T if order == "csc" else values
    major, minor = np.nonzero(scan)
    group.create_dataset("indices", data=minor, compression="gzip")
    group.create_dataset("data", data=scan[major, minor], compression="gzip")
    counts = np.bincount(major, minlength=len(scan))
    group["indptr"] = np.r_[0, np.cumsum(counts)]
    if convention == "native":
        group["shape"] = values.shape
    elif convention == "encoded":
        group.attrs["encoding-version"] = "0.1.0"
        group.attrs["encoding-type"] = order + "_matrix"
        group.attrs["shape"] = values.shape
    else:
        group.attrs["h5sparse_format"] = order
        group.attrs["h5sparse_shape"] = values.shape


def equal_market(text, matrix):
    title, shape, *lines = text.splitlines()
    assert title == "%%MatrixMarket matrix coordinate real general"
    n, p, count = map(int, shape.split())
    assert (n, p) == matrix.shape and len(lines) == count
    reconstructed = np.zeros_like(matrix)
    for line in lines:
        i, j, x = line.split()
        assert 1 <= int(i) <= n and 1 <= int(j) <= p
        reconstructed[int(i) - 1, int(j) - 1] += float(x)
    np.testing.assert_array_equal(reconstructed, matrix)


def sparse_exchange(cli, root, rscript, convert, native):
    x = np.zeros((5, 7))
    x[:, 1] = [1.5, -4.0, 5.0, 1.0, 3.0]
    x[4, 3], x[0, 5], x[2, 5] = 7, -3, 8.5
    sample_file = EXAMPLE.with_name("sites.mtx")
    normalize = EXAMPLE.with_name("normalize_mtx.yu")
    canonical = run(cli, "run", normalize, "--", sample_file)
    equal_market(canonical.decode(), x)
    dest = root / "sparse.h5"
    convert("from-mtx", "-", dest, "--block-entries", "2", stdin=canonical)
    with h5py.File(dest, "r") as handle:
        group = handle["matrix"]
        np.testing.assert_array_equal(group["shape"][:], x.shape)
        np.testing.assert_array_equal(group["indptr"][:], [0, 0, 5, 5, 6, 6, 8, 8])
        np.testing.assert_array_equal(group["indices"][:], [0, 1, 2, 3, 4, 4, 0, 2])
        np.testing.assert_array_equal(group["data"][:], x.T[x.T != 0])
    as_text = convert("to-mtx", dest, "-", "--block-entries", "1")
    assert as_text == canonical

    count = 0
    others = root / "formats.h5"
    formats = [("native", "csc"), ("encoded", "csr"), ("encoded", "csc"),
               ("h5sparse", "csr"), ("h5sparse", "csc")]
    with h5py.File(others, "w") as handle:
        for convention, order in formats:
            group = handle.create_group(f"{convention}_{order}")
            compressed(group, x, order, convention)
    with h5py.File(others, "r") as handle:
        for convention, order in formats:
            group = handle[f"{convention}_{order}"]
            for transpose in [True, False]:
                matrix = x.T if transpose else x
                n, p = matrix.shape
                for size in (1, 3, 4096):
                    for a, b, c, d in [(0, n, 0, p), (1, n - 1, 1, p - 1), (2, 2, 1, p), (0, n, 1, 1)]:
                        text = io.StringIO()
                        to_mtx(
                            group, text, transpose=transpose, block_entries=size, rows=(a, b), cols=(c, d)
                        )
                        equal_market(text.getvalue(), matrix[a:b, c:d])
                        if native:
                            options = ["--transpose"] if transpose else []
                            result = native(
                                "to-mtx", others, "-", "--group", group.name, *options,
                                "--block-entries", str(size), "--rows", str(a), str(b),
                                "--cols", str(c), str(d),
                            )
                            equal_market(result.decode(), matrix[a:b, c:d])
                        count += 1
    path = root / "row-order.mtx"
    convert("to-mtx", others, path, "--group", "encoded_csr", "--block-entries", "3")
    assert run(cli, "run", normalize, "--", path) == canonical
    if rscript:
        print(
            run(rscript, "--vanilla", HERE / "reference_hdf5.R", root, "sparse", sample_file)
            .decode()
            .strip()
        )
    print(
        f"{count} sparse rectangles matched, including empty axes, CSR → Yulang → CSC and split columns"
    )


def direct_sparse(cli, root):
    example = EXAMPLE.parents[1] / "hdf5/count_tiles.yu"
    summary = run(cli, "run", example, "--", root / "sparse.h5")
    if summary != b"(5, 7, (8, 19.0))\n":
        raise AssertionError(("sparse tile count", summary))
    # Same stored coordinates as the Matrix Market and R fixtures above.
    # Change only the logical orientation; both cuts use zero-based indices.
    path = root / "formats.h5"
    expected = []
    calls = []
    with h5py.File(path, "r") as handle:
        for key, group in handle.items():
            text = io.StringIO()
            to_mtx(group, text)
            lines = text.getvalue().splitlines()
            n, p, _ = map(int, lines[1].split())
            matrix = np.zeros((n, p))
            for line in lines[2:]:
                i, j, value = line.split()
                matrix[int(i) - 1, int(j) - 1] = float(value)
            for r_order in (False, True):
                x = matrix.T if r_order and key != "native_csc" else matrix
                calls.append(f'inspect "/{key}" {str(r_order).lower()}')
                expected.extend(([x.shape[0], x.shape[1]], x.ravel().tolist(),
                                 x[1:-1, 2:].ravel().tolist(), [], []))
    source = f"""use std::bioc::hdf5::*
my path = std::text::path::of_bytes: std::text::str::to_bytes {json.dumps(str(path), ensure_ascii=False)}
my inspect key orientation =
    my h = open_h5(dataset=key,hdf5array=orientation,path)
    my b = h.read_h5_rows 0 h.rows
    my c = h.read_h5_block 1 (h.rows-1) 2 h.cols
    h.close_h5
    say [h.rows,h.cols]
    say b.values
    say c.values
    say b.na
    say b.nan
"""
    result = run(cli, "run", stdin=(source + "\n".join(calls) + "\n").encode())
    actual = [json.loads(line) for line in result.splitlines()]
    if actual != expected:
        raise AssertionError("native HDF5 sparse rectangles or orientation differ")
    # The duplicate is outside the cut and is preceded by an explicit
    # zero. A table must not be exposed even for an unrelated slice.
    with h5py.File(path, "r+") as handle:
        g = handle.create_group("duplicate")
        g["shape"] = [4, 3]
        g["indptr"] = [0, 3, 3, 3]
        g["indices"] = [2, 0, 2]
        g["data"] = [0.0, 1.0, np.nan]
    failed = run(cli, "run", stdin=(source + 'my h = open_h5(dataset="/duplicate",path)\n'
                                   'say h.rows\n').encode(), error="duplicate sparse coordinate")
    if failed:
        raise AssertionError("duplicate was detected after exposing the table")
    print(f"{len(calls) * 2} native sparse cuts matched and duplicate coordinates rejected at open")


def sparse_edges(root):
    header = "%%MatrixMarket matrix coordinate real general\n"
    with h5py.File(root / "sparse-edges.h5", "w") as handle:
        for i, (n, p) in enumerate([(0, 0), (4, 0), (0, 4), (4, 5)]):
            name = f"empty{i}"
            from_mtx(io.StringIO(header + f"{n} {p} 0\n"), handle, group=name)
            buf = io.StringIO()
            to_mtx(handle[name], buf, block_entries=1)
            equal_market(buf.getvalue(), np.zeros((n, p)))
        huge = 2**53 + 3
        text = header + f"{huge} 3 2\n{huge - 1} 2 1.0\n{huge} 2 -3.0\n"
        from_mtx(io.StringIO(text), handle, group="large", block_entries=1)
        buf = io.StringIO()
        to_mtx(handle["large"], buf, rows=(huge - 2, huge), cols=(1, 2))
        equal_market(buf.getvalue(), np.array([[1.0], [-3.0]]))
        for j, (text, reason) in enumerate(
            [
                ("2 1 2\n1 1 1\n1 1 2", "column-ordered"),
                ("2 1 2\n2 1 1\n1 1 1", "column-ordered"),
                ("2 1 1\n1 1 0", "nonzeros"),
                ("2 2 1\n1 1 NaN", "decimal"),
                ("2 2 1\n0 1 1", "bounds"),
                ("2 1 1\n1 2 1", "bounds"),
                ("2 2 2\n1 2 3", "missing"),
                ("1 1 0\n1 1 3", "unexpected"),
            ]
        ):
            rejects(
                reason, from_mtx, io.StringIO(header + text), handle, group=f"bad{j}", block_entries=1
            )
        # A one-element attribute must select the same orientation as
        # its scalar value. A square shape alone cannot reveal a swap.
        square = np.array([[0.0, 2.0], [1.0, 3.0]])
        for convention in ("encoded", "h5sparse"):
            for order in ("csr", "csc"):
                g = handle.create_group(f"{convention}_{order}")
                compressed(g, square, order, convention)
                name = "encoding-type" if convention == "encoded" else "h5sparse_format"
                value = g.attrs[name]
                if convention == "encoded":
                    g.attrs["encoding-version"] = [b"0.1.0"]
                for tag in ([value], np.asarray([value.encode("ascii")])):
                    g.attrs[name] = tag
                    buf = io.StringIO()
                    to_mtx(g, buf, block_entries=1)
                    equal_market(buf.getvalue(), square)
                g.attrs[name] = [value, value]
                rejects("one string", to_mtx, g, io.StringIO())
        uint = handle.create_group("unsigned")
        uint["shape"] = np.array([huge, 1], dtype="u8")
        uint["indptr"] = np.array([0, 2], dtype="u8")
        uint["indices"] = np.array([huge - 2, huge - 1], dtype="u8")
        uint["data"] = np.array([1, 2], dtype="u8")
        buf = io.StringIO()
        to_mtx(uint, buf, rows=(huge - 2, huge))
        equal_market(buf.getvalue(), np.array([[1.0], [2.0]]))
        uint["indices"][1] = 2**64 - 1
        rejects("index", to_mtx, uint, io.StringIO())
        bad = handle.create_group("corrupt")
        compressed(bad, np.eye(3), "csc", "native")
        for name, index, value, reason in [
            ("indptr", 0, 1, "endpoints"),
            ("indptr", 1, 3, "pointer"),
            ("indices", 2, 3, "index"),
            ("data", 1, np.inf, "nonfinite"),
        ]:
            before = bad[name][index]
            bad[name][index] = value
            rejects(reason, to_mtx, bad, io.StringIO(), block_entries=1)
            bad[name][index] = before
        bad.attrs["shape"] = [3, 3]
        rejects("unambiguous", to_mtx, bad, io.StringIO())
    print(
        "Sparse endpoints, format attributes, order, bounds, missing records and indices above 2^53 checked"
    )


def native_layouts(root, convert):
    """Exercise native numeric conversions and selections with independent h5py writers."""
    path = root / "typed.h5"
    types = ["i1", "u1", ">i2", "u2", ">i4", "u4", "i8", ">u8", "f2", "f4", ">f8"]
    a = np.array([[1, 2, 7], [0, 3, 4]])
    huge = 2**53 + 3
    with h5py.File(path, "w") as h:
        h["r"] = [s.encode() for s in ("北", "南")]
        h["c"] = ["x", "y", "z"]
        for i, dtype in enumerate(types):
            h.create_dataset(f"typed{i}", data=a.astype(dtype), compression="gzip", chunks=(1, 2))
        h.create_dataset("enum", data=a, dtype=h5py.enum_dtype({"one": 1, "two": 2}, basetype="i2"))
        h["ints"] = np.array([[2**53, 2**53 + 1, 2**63]], dtype="u8")
        ambiguous = h.create_dataset("ambiguous", data=a)
        for name in ("r1", "r2"):
            ds = h.create_dataset(name, data=[b"a", b"b"])
            ds.make_scale(name)
            ambiguous.dims[0].attach_scale(ds)
        for name, kind in (("good", "f8"), ("bad", "u8")):
            m = h.create_group(name)
            m.attrs["encoding-type"] = np.array([b"csc_matrix"])
            m.attrs["encoding-version"] = [b"0.1.0"]
            m.attrs["shape"] = np.array([huge, 1], dtype="u8")
            m["indptr"] = np.array([0, 3], dtype="u8")
            m["indices"] = np.array([0, huge - 2, huge - 1], dtype="u8")
            m["data"] = np.array([np.nan if name == "good" else 2**64 - 1, 1, 2], dtype=kind)
    for i, _ in enumerate(types):
        result = convert("to-text", path, "-", "--dataset", f"typed{i}", "--row-ids", "r",
                         "--col-ids", "c", "--block-rows", "1", "--transpose")
        equal_table(result, ["x", "y", "z"], ["北", "南"], a.T.astype(float))
    out = root / "rejected.csv"
    for name, reason in (("enum", "real or integer"), ("ints", "exactly"),
                         ("ambiguous", "multiple dimension scales")):
        convert("to-text", path, out, "--dataset", name, error=reason)
        assert not out.exists()
    result = convert("to-text", path, "-", "--dataset", "ints", "--cols", "2", "3")
    equal_table(result, ["0"], ["2"], np.array([[float(2**63)]]))
    for name, reason in (("good", "nonfinite"), ("bad", "exactly")):
        opts = ["--group", name, "--block-entries", "2"]
        convert("to-mtx", path, out, *opts, error=reason)
        assert not out.exists()
        part = convert("to-mtx", path, "-", *opts, "--rows", str(huge - 2), str(huge))
        equal_market(part.decode(), np.array([[1.0], [2.0]]))
    print(f"Native converter matched {len(types)} gzip-compressed numeric types and sparse indices above 2^53")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--native", type=Path, help="run command-line checks with the Rust yu-hdf5 executable")
    parser.add_argument("--host", action="store_true", help="also exercise the Yulang CLI built with HDF5")
    parser.add_argument("--r", action="store_true", help="also check with R HDF5Array and prcomp")
    parser.add_argument("--rscript", default="Rscript")
    args = parser.parse_args()
    cli = args.cli.resolve()
    native = partial(run, args.native.resolve()) if args.native else None
    convert = native or partial(run, sys.executable, "-B", HERE / "hdf5_io.py")
    print(f"h5py {h5py.__version__}, HDF5 {h5py.version.hdf5_version}, NumPy {np.__version__}")
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        rectangles(root, native)
        rejection(root, convert)
        sparse_edges(root)
        if native:
            native_layouts(root, native)
        sparse_exchange(cli, root, args.rscript if args.r else None, convert, native)
        if args.host:
            direct_sparse(cli, root)
        multiline(cli, root, convert)
        nearest_sites(cli, root, convert)
        projection(cli, root, None, convert, args.host)
        if args.r:
            with tempfile.TemporaryDirectory() as rdir:
                projection(cli, Path(rdir), args.rscript, convert, args.host)


if __name__ == "__main__":
    main()
