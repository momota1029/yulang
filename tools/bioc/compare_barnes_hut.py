#!/usr/bin/env python3
"""Compare planar sparse t-SNE against independent recursive and dense references."""

import argparse
from pathlib import Path

import numpy as np
from scipy.spatial.distance import pdist, squareform

from compare import close, run
from compare_clusters import measurements
from compare_tsne import objective, probabilities


def cells(points, ids):
    local = points[ids]
    width = np.ptp(local, axis=0).max()
    children = []
    if width:
        separator = (local.min(axis=0) + local.max(axis=0))/2
        labels = (local > separator) @ np.array([1, 2])
        children = [cells(points, ids[labels == k]) for k in np.unique(labels)]
    return ids, width, local.mean(axis=0), children


def tree_force(points, angle):
    root = cells(points, np.arange(len(points)))

    def visit(i, node):
        ids, width, centroid, children = node
        delta = points[i]-centroid
        length = np.linalg.norm(delta)
        if children and (i in ids or width >= angle*length):
            return sum(visit(i, child) for child in children)
        count = len(ids)-int(i in ids)
        weight = 1./(1.+length**2)
        return np.array([count*weight, float(count > 0), *(count*weight**2*delta)])

    accum = np.array([visit(i, root) for i in range(len(points))])
    z, terms = accum[:, :2].sum(axis=0)
    return z, int(terms), accum[:, 2:]/z


def program(x, y, count, target):
    return f"""use std::bioc::barnes_hut::*
use std::bioc::neighbors::*
use std::bioc::tsne::*
use std::bioc::sparse::*
use std::bioc::delayed::*
my x = {measurements(x)}
my y = {measurements(y)}
my ref = x.kd_index
my p = ref.bh_probabilities {target} {count}
say p.joint.realize
for angle in [0.0,0.25,0.5,0.8]:
    my force = y.barnes_hut_forces angle
    my g = p.bh_tsne_objective angle y
    say force.normalizer
    say force.terms
    say force.repulsion
    say g.gradient
    say g.estimated_cost
my plan = tsne_options(learning_rate=0.3,exaggeration=3.0,2)
my a = p.bh_tsne_from plan 0.5 5 y
my first = p.bh_tsne_from plan 0.5 1 y
my b = first.resume_bh_tsne 4
say: a.coordinates == b.coordinates and a.velocity == b.velocity and a.gains == b.gains
say first.coordinates
my full = ref.bh_probabilities {target} {len(x)-1}
my exact = x.tsne_probabilities {target}
say (full.bh_tsne_from plan 0.0 4 y).coordinates
say (exact.tsne_from plan 4 y).coordinates
"""


def check_case(args, name, x, y, count, target):
    out = run(args, name, program(x, y, count, target))
    p, _ = probabilities(x, target, count)
    close(name + " sparse affinities", out[0], p.tolist())
    distance = squareform(pdist(y, "sqeuclidean"))
    q = 1./(1.+distance)
    np.fill_diagonal(q, 0.)
    attractive = (np.diag((p*q).sum(axis=1))-p*q) @ y
    exact, loss, gradient = objective(p, y)
    close(name + " dense force", out[1], q.sum())
    close(name + " zero angle", out[4:6], [gradient.tolist(), loss.sum()])
    if len(out) != 25 or not np.isclose(exact.sum(), 1.):
        raise AssertionError(name)
    for i, angle in enumerate((0., .25, .5, .8)):
        z, terms, force = tree_force(y, angle)
        estimate = loss.sum()+np.log(z/q.sum())
        block = out[1+5*i:6+5*i]
        expected = [z, terms, force.tolist(), (4*(attractive-force)).tolist(), estimate]
        close(f"{name} angle {angle}", block, expected)
        if angle == .5:
            # One warmup step, initial velocity zero, increased gains.
            first = y - .3*1.2*4*(3.*attractive-force)
            close(name + " first step", out[22], (first-first.mean(axis=0)).tolist())
    close(name + " resume", out[21], True)
    np.testing.assert_allclose(out[23], out[24], rtol=2.e-10, atol=1.e-12, err_msg=name)


def check_grid(args):
    side = 24
    program = f"""use std::bioc::barnes_hut::*
my side = {side}
my grid = (0..<(side*side)).map: \\i -> [1.0*(builtin::int_div i side),1.0*(builtin::int_mod i side)]
for theta in [0.25,0.5,0.75]:
    my f = grid.barnes_hut_forces theta
    say [f.cells,f.terms]
    say f.normalizer
    say f.repulsion
"""
    out = run(args, "bh_grid", program)
    grid = np.indices((side, side)).reshape((2, -1)).T.astype(float)
    n = len(grid)
    kernel = 1./(1.+squareform(pdist(grid, "sqeuclidean")))
    np.fill_diagonal(kernel, 0.)
    z = kernel.sum()
    force = (np.diag((kernel**2).sum(1))-kernel**2) @ grid / z
    previous = n*(n-1)
    print(f"{n} points, {previous} ordered pairs in the direct sum")
    for i, theta in enumerate([.25, .5, .75]):
        (size, terms), estimate, approx = out[i*3:i*3+3]
        if not n < size < 2*n or not n <= terms < previous:
            raise AssertionError((size, terms, previous))
        previous = terms
        relative = np.linalg.norm(force-approx)/np.linalg.norm(force)
        if not relative < theta**2:
            raise AssertionError((theta, relative))
        print(f"theta={theta}: {terms} terms, Z error {abs(estimate/z-1):.3%}, force error {relative:.3%}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    rng = np.random.default_rng(240)
    for i, (n, k, target) in enumerate([(12, 7, 2.1), (22, 9, 3.4), (31, 12, 4.5)]):
        x = rng.normal(size=(n, 4))
        y = rng.normal(size=(n, 2))
        if i == 1:
            y[1:4] = y[0]
        if i == 2:
            y[:, 1] = 2.
        check_case(args, f"bh_{i}", x, y, k, target)
    print("3 sparse affinity matrices, 12 tree results and 3 full-neighbor fits matched")
    check_grid(args)


if __name__ == "__main__":
    main()
