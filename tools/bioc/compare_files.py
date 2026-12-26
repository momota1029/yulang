#!/usr/bin/env python3
"""Compare native file-backed PCA on synthetic observations with NumPy LAPACK."""

import argparse
import csv
from dataclasses import dataclass, replace
import json
from pathlib import Path
import subprocess
import tempfile

import numpy as np

from compare import h5_input
from compare_randomized import Case as RandomCase, cases as randomized_cases, reference


@dataclass
class Case:
    name: str
    x: np.ndarray
    block: int
    center: bool = True
    scale: bool = False
    rank: int | None = None


def cases():
    rng = np.random.default_rng(307)
    x = rng.integers(-32, 32, (17, 6)).astype(float)
    yield Case("one_row_blocks", x, 1)
    yield Case("partial_last", x, 4, rank=3)
    yield Case("all_at_once", x, 64, scale=True)
    yield Case("wide", x[:4], 3, scale=True)
    yield Case("uncentered_rms", x.T, 2, center=False, scale=True, rank=3)
    yield Case("raw", x, 4, center=False)
    yield Case("shared_origin", x * 2.0 + 1e16, 5)
    yield Case("very_different_units", x * 10.0**np.arange(-300, 300, 100), 7, scale=True)
    yield Case("overflowing_difference", np.array([[1.4e308]] + [[-1.4e308]] * 3),
               3, scale=True)
    yield Case("tied", np.diag([4., 4., 2., 0., 0.]), 2, center=False)
    yield Case("one_direction", np.outer(x[:, 0], x[0]), 6)
    yield Case("many_blocks", rng.normal(size=(139, 4)), 9, rank=2)


def shape_cases():
    # Exercise both QR orientations, singletons, square and partial tiles.
    rng = np.random.default_rng(1807)
    sizes = [(2, 1), (3, 2), (3, 7), (4, 4), (7, 2), (11, 7),
             (17, 18), (19, 5), (32, 9), (67, 4), (2, 35), (12, 10)]
    for i, (n, p) in enumerate(sizes):
        for j, (center, scale) in enumerate([(False, False), (False, True), (True, False), (True, True)]):
            block = int(rng.integers(1, max(n, p) + 1))
            rank = min(n, p) if (4 * i + j) % 3 else 1
            x = rng.integers(-31, 32, size=(n, p)).astype(float)
            x[1] += x[0] == x[1]  # avoid a constant column even at n=2
            if center:
                x = x * 2 + 1e16
            elif scale:
                x *= 10.0**rng.integers(-230, 230, p)
            yield Case(f"shape_{n}x{p}_{j}", x, block, center, scale, rank)
    # A short file with many columns should reduce on the sample side.
    # The last feature block is partial, and scales span both extremes.
    x = rng.integers(-30, 31, size=(9, 129)).astype(float)
    i, j = np.indices(x.shape)
    x[(i + 2*j) % 7 == 0] = 0
    x = np.ldexp(x, np.linspace(-920, 920, 129, dtype=int))
    yield Case("wide_columns", x, 17, center=True, scale=True, rank=3)


def write_inputs(directory, x, new):
    ids = [f"channel {i}" for i in range(x.shape[1])]
    ids[0] = 'α, "north"'
    with (directory / "train.csv").open("w", encoding="utf-8-sig", newline="") as f:
        table = csv.writer(f)
        table.writerow([""] + ids)
        for i, row in enumerate(x):
            table.writerow([f"station,\n{i}", *row])
    with (directory / "new.tsv").open("w", encoding="utf-8", newline="") as f:
        table = csv.writer(f, delimiter="\t")
        table.writerow(["region"] + ids[::-1])
        for i, row in enumerate(new):
            table.writerow([f"east {i}", *row[::-1]])


def program(case):
    ids = list(range(1, case.x.shape[1] + 1))
    rank = f"just {case.rank}" if case.rank else "nil"
    center = str(case.center).lower()
    scale = str(case.scale).lower()
    return rf"""use std::bioc::files::*
use std::bioc::file_pca::*
my path s = std::text::path::of_bytes: std::text::str::to_bytes s
my x = csv_matrix(columns=just {ids},path "train.csv")
my y = tsv_matrix(path "new.tsv")
my p = fit_file_pca(center={center},scale={scale},block_size={case.block},rank={rank},x)
say: file_singular_values(center={center},scale={scale},block_size={case.block},x)
say p.sdev
say p.variance
say p.rotation
say: (p.fold_score_blocks {case.block} [] (\a i rows -> a+rows) x).state
say: (p.fold_score_blocks 2 [] (\a i rows -> a+rows) y).state
"""


def transform(case, new):
    # Retain small common-origin differences. For the extreme case do
    # the whole reference calculation in units of 1e308.
    unit = 1e308 if np.max(np.abs(case.x)) > 1e307 else 1.
    x = case.x / unit
    y = new / unit
    if case.center:
        delta = x - x[0]
        shift = delta.mean(axis=0)
        x, y = delta - shift, (y - x[0]) - shift
    if case.scale:
        size = np.max(np.abs(x), axis=0)
        norm = np.linalg.norm(x / size, axis=0) / np.sqrt(len(x) - 1)
        x, y = x / size / norm, y / size / norm
    return x, y


def compare(cli, directory, case, *, features=False, hdf5=False):
    # Hold out an additional midpoint. Reverse the order of its inputs
    # on disk, by column name in one layout and by row ID in the other.
    new = case.x[[1, 0, -1]].copy()
    new[-1] = case.x[0] / 2 + case.x[-1] / 2
    if features:
        sd, pct, v, scores, replay, test = feature_fit(cli, directory, case, new, hdf5=hdf5)
    else:
        write_inputs(directory, case.x, new)
        result = subprocess.run([cli, "run"], cwd=directory, input=program(case),
                                text=True, capture_output=True, timeout=120)
        if result.returncode:
            raise RuntimeError(f"{case.name}\n{result.stderr}")
        d, sd, pct, v, scores, test = (np.asarray(json.loads(line), dtype=float)
                                        for line in result.stdout.splitlines())
    z, y = transform(case, new)
    ref = np.linalg.svd(z, compute_uv=False)
    k = case.rank or len(ref)

    def same(label, actual, expected):
        np.testing.assert_allclose(actual, expected, rtol=2e-10, atol=2e-10,
                                   equal_nan=False, err_msg=f"{case.name} {label}")

    if features:
        same("training replay", replay, z @ v)
    else:
        same("all singular values", d, ref)
    same("sdev", sd, ref[:k] / np.sqrt(len(z) - 1))
    same("full denominator", pct, 100 * ref[:k]**2 / (ref @ ref))
    same("orthonormal rotation", v.T @ v, np.eye(k))
    # Invariant to the sign of each vector and to rotations in tied spaces.
    same("right singular subspaces", (z.T @ z @ v) / ref[0]**2,
         v * (ref[:k] / ref[0])**2)
    same("training", scores, z @ v)
    same("prediction", test, y @ v)


def feature_fit(cli, directory, c, unseen, *, hdf5=False):
    x = c.x
    p = x.shape[1]
    for name, values, order in [("fit", x, range(p)), ("holdout", unseen, reversed(range(p)))]:
        if hdf5:
            selected = list(order)
            h5_input(directory / f"{name}.h5", [f"v{j}" for j in selected],
                     [str(i) for i in range(len(values))], values[:, selected].T, r_order=name == "holdout")
            continue
        with (directory / f"{name}.csv").open("w", encoding="utf-8", newline="") as f:
            table = csv.writer(f)
            table.writerow(["id", *range(len(values))])
            for j in order:
                table.writerow([f"v{j}", *values[:, j]])
    options = f"center={str(c.center).lower()},scale={str(c.scale).lower()}"
    if isinstance(c, RandomCase):
        method = "random_h5_pca" if hdf5 else "random_feature_pca"
        fit = (f"{method}({options},oversample={c.extra},iterations={c.iterations},"
               f"seed={c.seed},{c.k},input)")
    else:
        rank = f"just {c.rank}" if c.rank else "nil"
        method = "pca_h5" if hdf5 else "pca_feature_file"
        fit = f"{method}({options},block_size={c.block},rank={rank},input)"
    if hdf5:
        imports = "use std::bioc::hdf5::*\nuse std::bioc::pcatools_hdf5::*"
        train = 'open_h5(path "fit.h5")'
        future = 'open_h5(hdf5array=true,path "holdout.h5")'
        project = "project_h5"
    else:
        imports = "use std::bioc::files::*\nuse std::bioc::pcatools_file::*"
        train = 'csv_matrix(path "fit.csv")'
        future = 'csv_matrix(path "holdout.csv")'
        project = "project_feature_file"
    program = f"""{imports}
use std::bioc::pcatools::*
my path name = std::text::path::of_bytes: std::text::str::to_bytes name
my input = {train}
my new = {future}
my fit = {fit}
say fit.sdev
say fit.variance
say fit.loadings
say fit.rotated
say: (fit.{project} input).rotated
say: (fit.{project} new).rotated
"""
    if hdf5:
        program += "input.close_h5\nnew.close_h5\n"
    result = subprocess.run([cli, "run"], cwd=directory, input=program, text=True,
                            capture_output=True, timeout=180)
    if result.returncode:
        raise RuntimeError(f"{c.name}\n{result.stderr}")
    return [np.asarray(json.loads(line), dtype=float) for line in result.stdout.splitlines()]


def compare_partial_features(cli, directory, c, *, hdf5=False):
    # Use dense reference draws even where values are zero.
    x = c.x
    n, p = x.shape
    unseen = np.arange(3*p, dtype=float).reshape(3, p) / 7 - 1
    sd, pct, v, scores, train, pred = feature_fit(cli, directory, c, unseen, hdf5=hdf5)
    shift = x.mean(axis=0) if c.center else np.zeros(p)
    unit = np.linalg.norm(x - shift, axis=0) / np.sqrt(n - 1) if c.scale else np.ones(p)
    z = (x - shift) / unit
    expected, axes = reference(replace(c, sparse=False), z)

    def same(label, actual, want):
        np.testing.assert_allclose(actual, want, rtol=2e-9, atol=2e-10, equal_nan=False,
                                   err_msg=f"{c.name} {label}")

    same("sdev", sd, expected / np.sqrt(n - 1))
    same("variance", pct, 100 * expected**2 / np.sum(z*z))
    same("basis", v.T @ v, np.eye(c.k))
    same("projection", scores @ v.T, (z @ axes) @ axes.T)
    same("training", scores, z @ v)
    same("replay", train, scores)
    same("reordered features", pred, ((unseen - shift) / unit) @ v)


def compare_spilled_samples(cli, directory):
    # Eight long feature rows span a file-backed block and an in-memory
    # tail. A nonzero common baseline makes retained padding observable.
    n, p = 1027, 8
    rng = np.random.default_rng(509)
    x = rng.integers(-25, 25, (n, p)) + 1_000_000
    with (directory / "long.csv").open("w", encoding="utf-8", newline="") as f:
        table = csv.writer(f)
        table.writerow(["id", *range(n)])
        for i, row in enumerate(x.T):
            table.writerow([f"v{i}", *row])
    ids = [0, 36, 37, 1025, 1026]
    program = f"""use std::bioc::files::*
use std::bioc::pcatools::*
use std::bioc::pcatools_file::*
use std::stats::*
my path = std::text::path::of_bytes: std::text::str::to_bytes "long.csv"
my f = csv_matrix(path)
my report (p:pca_result) =
    say: builtin::length p.rotated
    say p.sdev
    say p.variance
    say p.loadings
    say: gather {ids} p.rotated
report: pca_feature_file(scale=true,rank=just 3,block_size=37,f)
report: random_feature_pca(scale=true,oversample=1,seed=77,iterations=1,3,f)
"""
    result = subprocess.run([cli, "run"], cwd=directory, input=program, text=True,
                            capture_output=True, timeout=180)
    if result.returncode:
        raise RuntimeError(result.stderr)
    raw = list(map(json.loads, result.stdout.splitlines()))
    z = (x - x.mean(axis=0)) / x.std(axis=0, ddof=1)
    for i in range(2):
        rows, sd, pct, v, scores = raw[5*i:5*i+5]
        if rows != n:
            raise AssertionError(f"{rows} vs {n} samples")
        options = RandomCase("long", x, k=3, extra=1, seed=77, iterations=1,
                             sparse=False, scale=True, exact=i == 0)
        d, axes = reference(options, z)
        v = np.asarray(v)
        for actual, expected in [(sd, d / np.sqrt(n-1)), (pct, 100*d**2 / np.sum(z*z)),
                                 (v @ v.T, axes @ axes.T), (scores, z[ids] @ v)]:
            np.testing.assert_allclose(actual, expected, rtol=2e-9, atol=2e-10, equal_nan=False)


def compare_spilled_features(cli, directory):
    # 1,024 rows of 8 doubles fill the host's 64 KiB block. Use the
    # unflushed last row as well as rows near both ends of the first block.
    rng = np.random.default_rng(511)
    x = np.zeros((1031, 8), dtype=int)
    for i in [0, 12, 42, 50, 73, 155, 542, 803, 1023, 1030]:
        x[i] = rng.integers(-30, 30, size=8)
    with (directory / "features.csv").open("w", encoding="utf-8", newline="") as f:
        table = csv.writer(f)
        table.writerow(["key", *range(x.shape[1])])
        for i, row in enumerate(x):
            table.writerow([f"v{i}", *row])
    program = """use std::bioc::files::*
use std::bioc::pcatools::*
use std::bioc::pcatools_file::*
my path = std::text::path::of_bytes: std::text::str::to_bytes "features.csv"
my file = csv_matrix(path)
my fit = pca_feature_file(remove_var=just 0.99,scale=true,rank=just 3,block_size=4,file)
say fit.kept
say fit.sdev
say fit.variance
say fit.loadings
say fit.rotated
say: (fit.project_feature_file file).rotated
"""
    result = subprocess.run([cli, "run"], cwd=directory, input=program, text=True,
                            capture_output=True, timeout=180)
    if result.returncode:
        raise RuntimeError(result.stderr)
    ids, sd, pct, v, scores, pred = map(json.loads, result.stdout.splitlines())
    expected = np.argsort(-x.std(axis=1), kind="stable")[:10]
    np.testing.assert_array_equal(ids, expected)
    raw = x[expected].T
    z = (raw - raw.mean(axis=0)) / raw.std(axis=0, ddof=1)
    d = np.linalg.svd(z, compute_uv=False)
    for actual, want in [(sd, d[:3] / np.sqrt(len(z) - 1)),
                         (pct, 100 * d[:3]**2 / (d @ d)), (scores, z @ v), (pred, z @ v)]:
        np.testing.assert_allclose(actual, want, rtol=2e-10, atol=2e-10, equal_nan=False)


def compare_map_export(cli, directory):
    # Force the CSV header and the output row IDs to handle quotes, a
    # delimiter, UTF-8 and a number-like string. No sorting by sample ID.
    labels = ["港", "site, two", '"three"', "001"]
    x = np.array([[10, 11, 9, 10], [2, 0, 0, -2], [2, -2, -2, 2], [0, 5, -5, 0]])
    with (directory / "features.csv").open("w", encoding="utf-8", newline="") as handle:
        writer = csv.writer(handle)
        writer.writerow(["id", *labels])
        for i, row in enumerate(x):
            writer.writerow([f"value{i}", *row])
    example = Path(__file__).resolve().parents[2] / "examples/bioc/files/map_csv.yu"
    result = subprocess.run([cli, "run", example, "--", "features.csv"], cwd=directory,
                            capture_output=True, check=True, timeout=120)
    output = directory / "map.csv"
    output.write_bytes(result.stdout)
    with output.open(encoding="utf-8", newline="") as handle:
        header, *rows = csv.reader(handle)
    if header != ["", "PC1", "PC2", "UMAP1", "UMAP2"] or [row[0] for row in rows] != labels:
        raise AssertionError("map export changed the axes or sample IDs")
    table = np.array([row[1:] for row in rows], dtype=float)
    u, s, _ = np.linalg.svd((x - x.mean(axis=1, keepdims=True)).T, full_matrices=False)
    pcs = u[:, :2] * s[:2]
    np.testing.assert_allclose(table[:, :2] @ table[:, :2].T, pcs @ pcs.T, atol=2e-10, rtol=2e-10)

    # Reopen the actual file with Yulang and refit on the exported scores.
    script = r"""use std::bioc::files::*
use std::bioc::umap::*
my path = std::text::path::of_bytes: std::text::str::to_bytes "map.csv"
my ids = ["港","site, two","\u{22}three\u{22}","001"]
my add state i key row =
    if not (ids[i] == key): builtin::abort "incorrect sample ID"
    say row
    state+[[row[0],row[1]]]
my parsed = (csv_matrix(path)).fold_feature_rows 0 [] add
say: (parsed.state.umap 25 3 2 80).coordinates
"""
    replay = subprocess.run([cli, "run"], cwd=directory, input=script, text=True,
                            capture_output=True, timeout=120)
    if replay.returncode:
        raise RuntimeError(replay.stderr)
    *values, layout = map(json.loads, replay.stdout.splitlines())
    np.testing.assert_array_equal(values, table)
    np.testing.assert_array_equal(layout, table[:, 2:])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--shapes", action="store_true", help="also vary dimensions, rank, units and block size")
    parser.add_argument("--hdf5", action="store_true", help="also check HDF5 feature matrices (requires h5py)")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="yu-bioc-files-") as name:
        compare_map_export(args.cli.resolve(), Path(name))
        print("map_export passed")
        inputs = [*cases(), *shape_cases()] if args.shapes else cases()
        for case in inputs:
            for features in (False, True):
                compare(args.cli.resolve(), Path(name), case, features=features)
                print("features" if features else "samples", case.name, "passed")
            if args.hdf5:
                compare(args.cli.resolve(), Path(name), case, features=True, hdf5=True)
                print("hdf5", case.name, "passed")
        compare_spilled_features(args.cli.resolve(), Path(name))
        print("spilled_features passed")
        compare_spilled_samples(args.cli.resolve(), Path(name))
        print("spilled_samples passed")
        for case in randomized_cases():
            compare_partial_features(args.cli.resolve(), Path(name), case)
            print("sampled_" + case.name, "passed")
            if args.hdf5:
                compare_partial_features(args.cli.resolve(), Path(name), case, hdf5=True)
                print("hdf5_sampled_" + case.name, "passed")


if __name__ == "__main__":
    main()
