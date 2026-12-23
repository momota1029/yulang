"""Scalar callbacks and one-thread NumPy, also callable as a fresh process."""

MATRICES = ("wide", "dense")


def python_case(case, vector):
    if vector:
        import numpy as np

    if case == "average":
        if vector:
            return (np.mean(0.25 * np.arange(200000, dtype=np.float64) - 1024.0),)
        import statistics
        return (statistics.fmean([0.25 * i - 1024.0 for i in range(200000)]),)

    if case in MATRICES:
        if case == "wide":
            x = np.zeros((64000, 4), order="F")
            for j in range(4):
                x[j*16000:(j+1)*16000, j] = j + 1
        else:
            x = 1.0 / (np.arange(1, 5)[:, None] + np.arange(1, 64001) / 64000.0)
            x = x.T
        return (*np.linalg.svd(x, compute_uv=False), *np.linalg.svd(x.T, compute_uv=False))

    if case == "scalar":
        def step(x, y):
            return x + 1.0 if x < y else x - 1.0
        s = 0.0
        for _ in range(500000):
            s = step(s, 100.0)
        return (s,)

    def affine(k):
        if vector:
            return lambda x: np.where(x < 70000, k*x+1, x-k)
        return lambda x: k*x+1 if x < 70000 else x-k

    answer = []
    for f in (affine(2), lambda x: x*x-5, affine(7)):
        if case == "higher":
            answer.append(f(np.arange(200000)).sum() if vector else sum(map(f, range(200000))))
        else:
            y = f(np.arange(1, 200001)) if vector else list(map(f, range(1, 200001)))
            answer.extend((y[0], y[79999], y[199999]))
            del y
    return answer


if __name__ == "__main__":
    import sys
    case, mode = sys.argv[1:]
    print(*python_case(case, mode == "NumPy"))
