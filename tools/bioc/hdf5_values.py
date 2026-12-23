"""Shared numeric and coordinate checks for HDF5 interchange."""

import math
import re
import struct

import h5py
import numpy as np

# R's arithmetic.c checks the low word only, including quieted NA values.
R_NA = struct.unpack(">d", struct.pack(">Q", 0x7FF0000000000000 | 1954))[0]


def missing_token(x):
    if not math.isnan(x):
        return x
    return "NA" if struct.unpack(">Q", struct.pack(">d", x))[0] & 0xFFFFFFFF == 1954 else "NaN"


def field_value(text, allow_missing, distinguish_missing):
    if distinguish_missing:
        if text in ("", "NA"):
            return R_NA
        if text == "NaN":
            return np.nan
    if allow_missing and text in ("", "NA"):
        return np.nan
    return number(text)


def dataset_at(handle, name):
    obj = handle[name]
    if not isinstance(obj, h5py.Dataset):
        raise TypeError(f"{name} is not a dataset")
    return obj


def interval(bounds, extent):
    start, stop = (0, extent) if bounds is None else bounds
    if not 0 <= start <= stop <= extent:
        raise ValueError(f"interval [{start},{stop}) outside [0,{extent})")
    return slice(start, stop)


def flag(ds, name):
    values = np.asarray(ds.attrs.get(name, 0))
    return values.size == 1 and values.item() == 1


def numeric_block(block, int_na, *, allow_missing=False):
    missing = block == -(2**31) if int_na else None
    if int_na and not allow_missing and np.any(missing):
        raise ValueError("missing R integer")
    if block.dtype.kind in "iu" and block.dtype.itemsize == 8:
        large = block > 2**53
        if block.dtype.kind == "i":
            large |= block < -(2**53)
        if any(int(x) != int(float(x)) for x in block[large]):
            raise ValueError("integer cannot be represented exactly as binary64")
    values = block.astype(np.float64, copy=False)
    if int_na and allow_missing:
        values[missing] = R_NA
    if np.any(np.isinf(values)) or (not allow_missing and np.any(np.isnan(values))):
        raise ValueError("nonfinite matrix entry")
    return values


DECIMAL = re.compile(r"[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?")


def number(text):
    text = text.strip()
    if not DECIMAL.fullmatch(text):
        raise ValueError("expected a decimal number")
    x = float(text)
    if not math.isfinite(x):
        raise ValueError("nonfinite matrix entry")
    if abs(x) >= 2**53 and text.lstrip("+-").isdigit() and int(x) != int(text):
        raise ValueError("integer cannot be represented exactly as binary64")
    return x
