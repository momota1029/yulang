#!/usr/bin/env python3
"""Exchange numeric HDF5 matrices with labeled UTF-8 tables or Matrix Market coordinates."""

import argparse
import csv
import os
import sys
import tempfile
from contextlib import contextmanager, nullcontext
from pathlib import Path

import h5py
import numpy as np
from hdf5_sparse import from_mtx, to_mtx
from hdf5_values import dataset_at, field_value, flag, interval, missing_token, numeric_block


def check_id(key, seen):
    if not key or "\0" in key:
        raise ValueError("expected a nonempty identifier without NUL")
    if key in seen:
        raise ValueError(f"duplicate identifier {key[:60]!r}")
    seen.add(key)
    return key


def labels(data, axis, name, extent, span, hdf5array):
    if name:
        ids = dataset_at(data.file, name)
    else:
        scales = data.dims[axis]
        if not len(scales):
            return [str(i) for i in range(span.start, span.stop)]
        if len(scales) != 1:
            raise ValueError("multiple dimension scales, specify an ID dataset")
        ids = scales[0]
        if (ids.attrs.get("NAME") == b"dimnames") != hdf5array:
            raise ValueError("dimension scale layout mismatch, check --hdf5array or specify ID datasets")
    if ids.shape != (extent,) or h5py.check_string_dtype(ids.dtype) is None:
        raise ValueError(f"expected {extent} strings in {ids.name}")
    # rhdf5 can store UTF-8 bytes even in a fixed-length ASCII dataset.
    names = ids.asstr(encoding="utf-8")[span].tolist()
    if flag(ids, "as.na") and "NA" in names:
        raise ValueError(f"missing identifier in {ids.name}")
    seen = set()
    return [check_id(s, seen) for s in names]


def to_text(
    data,
    stream,
    *,
    tsv=False,
    hdf5array=False,
    transpose=False,
    rows=None,
    cols=None,
    row_ids=None,
    col_ids=None,
    block_rows=64,
    allow_missing=False,
    distinguish_missing=False,
):
    """Select logical rows and columns *after* the optional transpose."""
    kind = data.dtype
    if (
        data.ndim != 2
        or kind.kind not in "iuf"
        or kind.itemsize > 8
        or h5py.check_enum_dtype(kind) is not None
    ):
        raise ValueError("expected a two-dimensional real or integer dataset")
    if block_rows < 1:
        raise ValueError("block_rows must be positive")
    # HDF5Array reverses the value dimensions, but keeps the R order
    # for dimension scales. Apply the requested transpose to both.
    shape = data.shape[::-1] if hdf5array else data.shape
    if transpose:
        rows, cols = cols, rows
    r, c = interval(rows, shape[0]), interval(cols, shape[1])
    names = labels(data, 0, row_ids, shape[0], r, hdf5array)
    columns = labels(data, 1, col_ids, shape[1], c, hdf5array)
    if transpose:
        r, c, names, columns = c, r, columns, names
    if not columns:
        raise ValueError("no file columns")

    writer = csv.writer(
        stream, delimiter="\t" if tsv else ",", lineterminator="\n", quoting=csv.QUOTE_NONNUMERIC
    )
    writer.writerow(["", *columns])
    int_na = kind.kind == "i" and kind.itemsize == 4 and flag(data, "rhdf5-NA.OK")
    for i in range(r.start, r.stop, block_rows):
        part = slice(i, min(i + block_rows, r.stop))
        block = data[c, part].T if hdf5array != transpose else data[part, c]
        checked = numeric_block(block, int_na, allow_missing=allow_missing or distinguish_missing)
        for k, values in enumerate(checked, start=i - r.start):
            row = values.tolist()
            if distinguish_missing:
                row = [missing_token(x) for x in row]
            elif allow_missing:
                row = [None if x != x else x for x in row]
            writer.writerow([names[k], *row])


def axis_dataset(group, data, axis, names, hdf5array):
    ids = group.create_dataset(str(axis + 1), data=names, dtype=h5py.string_dtype("utf-8"))
    ids.make_scale("dimnames" if hdf5array else ("row_ids", "col_ids")[axis])
    data.dims[axis].attach_scale(ids)


def from_text(stream, handle, *, dataset="/matrix", tsv=False, hdf5array=False, block_rows=64,
              allow_missing=False, distinguish_missing=False):
    """Read a header, then extend the dataset in complete row batches."""
    if block_rows < 1:
        raise ValueError("block_rows must be positive")
    reader = csv.reader(stream, delimiter="\t" if tsv else ",", strict=True)
    header = next(reader, [])
    if len(header) < 2:
        raise ValueError("expected row names and at least one numeric column")
    seen = set()
    columns = [check_id(s, seen) for s in header[1:]]
    width = len(columns)
    shape = (width, 0) if hdf5array else (0, width)
    limit = (width, None) if hdf5array else (None, width)
    data = handle.create_dataset(dataset, shape=shape, maxshape=limit, dtype="f8")
    if distinguish_missing:
        data.attrs["rhdf5-NA.OK"] = np.int32(1)
    group = data.parent.create_group("." + data.name.rsplit("/", 1)[1] + "_dimnames")
    axis_dataset(group, data, 1, columns, hdf5array)

    seen = set()
    names = []
    batch = []

    def flush():
        end = len(names)
        part = slice(end - len(batch), end)
        data.resize(end, axis=1 if hdf5array else 0)
        if hdf5array:
            data[:, part] = np.asarray(batch).T
        else:
            data[part, :] = np.asarray(batch)
        batch.clear()

    for index, record in enumerate(reader, start=1):
        if len(record) != width + 1:
            raise ValueError(f"wrong field count in data record {index}")
        names.append(check_id(record[0], seen))
        try:
            batch.append([field_value(s, allow_missing, distinguish_missing)
                          for s in record[1:]])
        except ValueError as exc:
            raise ValueError(f"data record {index} contains an invalid value ({exc})") from exc
        if len(batch) == block_rows:
            flush()
    if batch:
        flush()
    axis_dataset(group, data, 0, names, hdf5array)


@contextmanager
def output_file(path):
    # Publish only a complete file. The final link also rejects a path
    # that another writer created after the conversion started.
    if os.path.lexists(path):
        raise FileExistsError(f"output already exists at {path}")
    with tempfile.TemporaryDirectory(dir=path.parent) as folder:
        temp = Path(folder) / "output"
        yield temp
        os.link(temp, path)


def write_hdf5(args, stream, handle):
    if args.direction == "from-text":
        from_text(
            stream,
            handle,
            dataset=args.dataset,
            allow_missing=args.allow_missing,
            distinguish_missing=args.distinguish_missing,
            tsv=args.tsv,
            hdf5array=args.hdf5array,
            block_rows=args.block_rows,
        )
    else:
        from_mtx(stream, handle, group=args.group, block_entries=args.block_entries)


def read_hdf5(args, handle, stream):
    region = {"transpose": args.transpose, "rows": args.rows, "cols": args.cols}
    if args.direction == "to-text":
        to_text(
            dataset_at(handle, args.dataset),
            stream,
            allow_missing=args.allow_missing,
            distinguish_missing=args.distinguish_missing,
            tsv=args.tsv,
            hdf5array=args.hdf5array,
            block_rows=args.block_rows,
            row_ids=args.row_ids,
            col_ids=args.col_ids,
            **region,
        )
    else:
        to_mtx(handle[args.group], stream, block_entries=args.block_entries, **region)


def convert(args):
    if args.direction in ("from-text", "from-mtx"):
        if args.output == Path("-"):
            raise ValueError("HDF5 output needs a file")
        with output_file(args.output) as temp:
            source = (
                nullcontext(sys.stdin)
                if args.input == Path("-")
                else args.input.open("r", encoding="utf-8-sig", newline="")
            )
            with source as stream, h5py.File(temp, "w") as handle:
                write_hdf5(args, stream, handle)
    else:
        if args.input == Path("-"):
            raise ValueError("HDF5 input needs a file")
        with h5py.File(args.input, "r") as handle:
            if args.output == Path("-"):
                read_hdf5(args, handle, sys.stdout)
            else:
                with (
                    output_file(args.output) as temp,
                    temp.open("w", encoding="utf-8", newline="") as stream,
                ):
                    read_hdf5(args, handle, stream)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="direction", required=True)
    export = commands.add_parser("to-text", help="read a dense dataset into a keyed CSV or TSV")
    ingest = commands.add_parser("from-text", help="write a dense dataset from a keyed CSV or TSV")
    coordinates = commands.add_parser("to-mtx", help="read CSC or CSR into Matrix Market coordinates")
    columns = commands.add_parser(
        "from-mtx", help="write an H5SparseMatrix CSC group from print_mtx output"
    )
    for cmd in (export, ingest, coordinates, columns):
        cmd.add_argument("input", type=Path, help="input path (- for text on stdin)")
        cmd.add_argument("output", type=Path, help="new output path (- for text on stdout)")
    for cmd in (export, ingest):
        cmd.add_argument("--dataset", default="/matrix", help="numeric dataset path (default /matrix)")
        cmd.add_argument(
            "--hdf5array", action="store_true", help="use R HDF5Array orientation and dimnames"
        )
        cmd.add_argument("--block-rows", type=int, default=64, help="rows per batch (default 64)")
        cmd.add_argument("--tsv", action="store_true", help="use TSV instead of CSV")
        modes = cmd.add_mutually_exclusive_group()
        modes.add_argument("--allow-missing", action="store_true",
                           help="exchange NaN or marked R integer NA with missing numeric fields")
        modes.add_argument("--distinguish-missing", action="store_true",
                           help="use NA for R missing values and NaN for other NaNs, blanks read as NA")
    for cmd in (coordinates, columns):
        cmd.add_argument("--group", default="/matrix", help="sparse group path (default /matrix)")
        cmd.add_argument(
            "--block-entries", type=int, default=4096, help="entries per batch (default 4096)"
        )
    for cmd in (export, coordinates):
        cmd.add_argument("--transpose", action="store_true", help="transpose before slicing")
        for axis in ("row", "col"):
            cmd.add_argument(
                f"--{axis}s",
                type=int,
                nargs=2,
                metavar=("START", "STOP"),
                help=f"zero-based {axis} interval [START, STOP) in the output orientation",
            )
    for axis in ("row", "col"):
        export.add_argument(f"--{axis}-ids", help=f"{axis} ID dataset path before transpose")
    args = parser.parse_args()
    if args.input == Path("-"):
        sys.stdin.reconfigure(encoding="utf-8-sig", newline="")
    if args.output == Path("-"):
        sys.stdout.reconfigure(encoding="utf-8", newline="")
    # Older Windows builds of _csv take a 32-bit C long.
    csv.field_size_limit(min(sys.maxsize, 2**31 - 1))
    try:
        convert(args)
    except (OSError, KeyError, ValueError, TypeError, RuntimeError, OverflowError, csv.Error) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
