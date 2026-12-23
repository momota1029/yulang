"""Bounded conversion between CSC/CSR groups and Matrix Market coordinates."""

import h5py
import numpy as np
from hdf5_values import dataset_at, flag, interval, number, numeric_block


def attr_text(value):
    values = np.asarray(value)
    if values.size == 1:
        item = values.item()
        if isinstance(item, bytes):
            return item.decode("ascii")
        if isinstance(item, str):
            return item
    raise ValueError("expected a sparse format attribute with one string")


def layout(group):
    if not isinstance(group, h5py.Group):
        raise TypeError("expected an HDF5 group")
    attrs = group.attrs
    native = "shape" in group
    encoded = "encoding-type" in attrs or "shape" in attrs
    sparse = "h5sparse_format" in attrs or "h5sparse_shape" in attrs
    if native + encoded + sparse != 1:
        raise ValueError("expected one unambiguous sparse layout")
    if native:
        # H5SparseMatrix uses the shape dataset in the same order as CSC.
        dims = dataset_at(group, "shape")
        if dims.shape != (2,):
            raise ValueError("expected two extents")
        shape = dims[...]
        order = "csc"
    elif encoded:
        if attr_text(attrs["encoding-version"]) != "0.1.0":
            raise ValueError("unsupported sparse encoding version")
        kind = attr_text(attrs["encoding-type"])
        if kind not in ("csr_matrix", "csc_matrix"):
            raise ValueError("expected a CSR or CSC encoding")
        order = kind[:3]
        shape = np.asarray(attrs["shape"])
    else:
        order = attr_text(attrs["h5sparse_format"])
        if order not in ("csc", "csr"):
            raise ValueError("expected CSR or CSC")
        shape = np.asarray(attrs["h5sparse_shape"])
    if shape.shape != (2,) or shape.dtype.kind not in "iu" or not all(0 <= int(x) < 2**63 for x in shape):
        raise ValueError("expected two nonnegative integer extents")
    return order, int(shape[0]), int(shape[1])


def vector(group, name, kinds):
    ds = dataset_at(group, name)
    if (
        ds.ndim != 1
        or ds.dtype.kind not in kinds
        or ds.dtype.itemsize > 8
        or h5py.check_enum_dtype(ds.dtype) is not None
    ):
        raise ValueError(f"invalid {name} vector")
    return ds


def spans(start, end, size):
    for i in range(start, end, size):
        yield i, min(end, i + size)


def to_mtx(group, stream, *, block_entries=4096, transpose=False, rows=None, cols=None):
    """Write a rectangle in source storage order without a dense intermediate."""
    if block_entries < 1:
        raise ValueError("block_entries must be positive")
    order, n, p = layout(group)
    if transpose:
        n, p = p, n
    r, c = interval(rows, n), interval(cols, p)
    by_col = (order == "csc") != transpose
    major, minor, extent, width = (c, r, p, n) if by_col else (r, c, n, p)
    offsets = vector(group, "indptr", "iu")
    indices = vector(group, "indices", "iu")
    values = vector(group, "data", "iuf")
    count = len(values)
    if (
        len(indices) != count
        or len(offsets) != extent + 1
        or int(offsets[0]) != 0
        or int(offsets[-1]) != count
    ):
        raise ValueError("inconsistent sparse vector lengths or endpoints")
    start, end = int(offsets[major.start]), int(offsets[major.stop])
    if not 0 <= start <= end <= count:
        raise ValueError("invalid sparse pointer")
    whole = minor.start == 0 and minor.stop == width

    def select(ids):
        if np.any(ids < 0) or np.any(ids >= width):
            raise ValueError("sparse index out of bounds")
        return slice(None) if whole else (ids >= minor.start) & (ids < minor.stop)

    # Only a clipped minor axis requires an extra count pass over indices.
    records = (
        end - start
        if whole
        else sum(int(np.count_nonzero(select(indices[a:b]))) for a, b in spans(start, end, block_entries))
    )
    stream.write("%%MatrixMarket matrix coordinate real general\n")
    stream.write(f"{r.stop - r.start} {c.stop - c.start} {records}\n")
    int_na = values.dtype.kind == "i" and values.dtype.itemsize == 4 and flag(values, "rhdf5-NA.OK")
    for lo, hi in spans(major.start, major.stop, block_entries):
        ptr = offsets[lo : hi + 1]
        if int(ptr[0]) < start or int(ptr[-1]) > end or np.any(ptr[1:] < ptr[:-1]):
            raise ValueError("invalid sparse pointer")
        ptr = ptr.astype(np.int64, copy=False)
        for a, b in spans(int(ptr[0]), int(ptr[-1]), block_entries):
            ids = indices[a:b]
            keep = select(ids)
            js = np.searchsorted(ptr, np.arange(a, b, dtype=np.int64)[keep], side="right") - 1
            xs = numeric_block(values[a:b][keep], int_na)
            for j, i, x in zip(js, ids[keep], xs, strict=True):
                u = lo + int(j) - major.start + 1
                v = int(i) - minor.start + 1
                row, col = (v, u) if by_col else (u, v)
                stream.write(f"{row} {col} {float(x)}\n")


def natural(text):
    if not text.isascii() or not text.isdecimal() or int(text) >= 2**63:
        raise ValueError("expected a nonnegative integer below 2^63")
    return int(text)


def from_mtx(stream, handle, *, group="/matrix", block_entries=4096):
    """Consume canonical real general coordinates, as emitted by print_mtx."""
    if block_entries < 1:
        raise ValueError("block_entries must be positive")
    header = next(stream, "").lower().split()
    if header != ["%%matrixmarket", "matrix", "coordinate", "real", "general"]:
        raise ValueError("expected Matrix Market coordinate real general")
    records = (s.split() for line in stream if (s := line.strip()) and not s.startswith("%"))
    dims = next(records, [])
    if len(dims) != 3:
        raise ValueError("invalid Matrix Market dimensions")
    n, p, count = map(natural, dims)
    if count > n * p:
        raise ValueError("too many records for canonical CSC")

    target = handle.require_group(group)
    target.create_dataset("shape", data=[n, p], dtype="i8")
    offsets = target.create_dataset("indptr", shape=(p + 1,), dtype="i8", chunks=True, fillvalue=count)
    indices = target.create_dataset("indices", shape=(count,), dtype="i8", chunks=True)
    data = target.create_dataset("data", shape=(count,), dtype="f8", chunks=True)
    last_col = last_row = -1
    rows, cols, values = [], [], []
    seen = 0

    def flush():
        first = seen - len(rows)
        indices[first:seen] = rows
        data[first:seen] = values
        # Pointer j is the index of the first stored column >= j. A
        # run crossing a batch boundary already has its start recorded.
        major = np.asarray(cols, dtype=np.int64)
        for a, b in spans(previous + 1, cols[-1] + 1, block_entries):
            offsets[a:b] = first + np.searchsorted(major, np.arange(a, b, dtype=np.int64))
        rows.clear()
        cols.clear()
        values.clear()

    previous = -1
    for fields in records:
        if len(fields) != 3 or seen >= count:
            raise ValueError("unexpected Matrix Market record")
        i, j = natural(fields[0]) - 1, natural(fields[1]) - 1
        x = number(fields[2])
        if not (0 <= i < n and 0 <= j < p):
            raise ValueError("Matrix Market coordinate out of bounds")
        if x == 0 or (j, i) <= (last_col, last_row):
            raise ValueError(
                "expected strictly column-ordered nonzeros, use read_mtx and print_mtx first"
            )
        rows.append(i)
        cols.append(j)
        values.append(x)
        seen += 1
        last_col, last_row = j, i
        if len(rows) == block_entries:
            flush()
            previous = last_col
    if seen != count:
        raise ValueError("missing Matrix Market records")
    if rows:
        flush()
    # The fill value supplies trailing empty columns and the final endpoint.
