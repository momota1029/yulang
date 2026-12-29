"""Use one numerical library per resident worker and allocate inputs on each run."""
import sys
import numpy as np

scipy = sys.argv[1] == "scipy"
if scipy:
    from scipy.linalg.blas import ddot, dgemm, dgemv


def grid(n):
    v = np.arange(n, dtype=np.float64)
    i, j = v[:, None], v[None, :]
    a = (i - j) / 256
    np.fill_diagonal(a, 4.0)
    return a, i, j


def run(index):
    if index == 0:
        v = (np.arange(200000, dtype=np.float64) - 100000) * 0.25
        return ddot(v, v) if scipy else v @ v
    if index == 1:
        a, i, j = grid(256)
        b = np.where(i + j < 256, i + 2*j - 256, i - j) / 128
        u = np.ones(256)
        if scipy:
            # Supply Fortran-contiguous transposes to the BLAS wrappers.
            ct = dgemm(1, b.T, a.T)
            return ddot(dgemv(1, ct, u, trans=1), u)
        c = a @ b
        return (c @ u) @ u
    a, _, _ = grid(96)
    g = dgemm(1, a.T, a.T, trans_a=1) if scipy else a @ a.T
    return g[0, 0] + g[7, 24] + g[95, 95]


print("ready", flush=True)
for line in sys.stdin:
    index, count = map(int, line.split())
    print(sum(run(index) for _ in range(count)), flush=True)
