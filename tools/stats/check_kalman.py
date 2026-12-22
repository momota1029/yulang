"""State estimates by joint Gaussian conditioning, R and statsmodels."""

import json

import numpy as np
from scipy import linalg, stats


def state_estimates(suite, use_r, use_statsmodels):
    rng = np.random.default_rng(302)
    n, p, h = 13, 3, 4
    size = n + h
    a = rng.normal(size=p)
    prior = np.array([[1, 0.2, -0.1], [0.2, 2, 0.5], [-0.1, 0.5, 0.8]])
    shocks = rng.normal(size=(p, 2)) / 2
    t = np.array([[0.7, 0.3, -0.5], [0.0, 1, 0.25], [0.1, 0, 0.9]])
    r = 0.3
    x = rng.normal(size=(size, p))
    y = rng.normal(size=n)
    mask = np.array(
        [False, True, True, False, True, True, True, False, False, True, True, True, False]
    )
    # Express all states as linear combinations of independent shocks.
    transform = np.zeros((size * p, size * p))
    for i in range(size):
        for j in range(i + 1):
            transform[i * p : i * p + p, j * p : j * p + p] = np.linalg.matrix_power(t, i - j)
    mean = transform[:, :p] @ a
    cov = transform @ linalg.block_diag(prior, *([shocks @ shocks.T] * (size - 1))) @ transform.T
    measured = linalg.block_diag(*x)
    mu = measured @ mean
    var = measured @ cov @ measured.T + np.eye(size) * r
    observations = np.flatnonzero(mask)

    def conditional(i, until):
        idx = observations[observations < until]
        cross = cov[i * p : i * p + p] @ measured[idx].T
        gain = np.linalg.solve(var[np.ix_(idx, idx)], cross.T).T
        centre = mean[i * p : i * p + p] + gain @ (y[idx] - mu[idx])
        updated = cov[i * p : i * p + p, i * p : i * p + p] - gain @ cross.T
        return centre, updated

    predicted, pc = map(np.array, zip(*(conditional(i, i) for i in range(size))))
    filtered, fc = map(np.array, zip(*(conditional(i, i + 1) for i in range(n))))
    smoothed, sc = map(np.array, zip(*(conditional(i, n) for i in range(n))))
    values = (predicted * x).sum(axis=1)
    variances = r + np.einsum("ni,nij,nj->n", x, pc, x)
    ll = stats.multivariate_normal.logpdf(
        y[mask], mu[observations], var[np.ix_(observations, observations)]
    )
    setup = f"""
my m = state_space {{initial:{a.tolist()},prior:{prior.tolist()},transition:{t.tolist()},
                     shocks:{shocks.tolist()},noise:{r}}}
my data = {{values:{y.tolist()},present:{json.dumps(mask.tolist())}}}
my f = m.filter_missing {x[:n].tolist()} data
my s = f.smooth
my pred = f.forecast_design 0.9 {x[n:].tolist()}
"""
    cases = [
        ("f.log_likelihood", ll),
        ("f.predicted", predicted[:n]),
        ("f.filtered", filtered),
        ("f.indices", observations),
        ("f.variances", variances[:n]),
        ("f.predictions", values[:n]),
        ("f.fitted_pairs.fitted", values[observations]),
        ("f.standardized", (y[mask] - values[observations]) / np.sqrt(variances[observations])),
        ("f.next_mean", predicted[n]),
        ("f.next_covariance", pc[n]),
        ("s.means", smoothed),
        ("s.signal", (smoothed * x[:n]).sum(axis=1)),
        ("s.signal_variance", np.einsum("ni,nij,nj->n", x[:n], sc, x[:n])),
        ("pred.estimate", values[n:]),
        ("pred.stderr", np.sqrt(variances[n:])),
        ("pred.upper", values[n:] + stats.norm.ppf(0.95) * np.sqrt(variances[n:])),
    ]
    for i in [0, 1, 4, 7, 9, 12]:
        cases.extend(
            [
                (f"f.prior_covariance {i}", pc[i]),
                (f"f.filtered_covariance {i}", fc[i]),
                (f"s.covariance {i}", sc[i]),
            ]
        )
    suite.run(["::kalman", "::methods"], setup, cases, atol=5e-12)
    if use_statsmodels:
        from statsmodels.tsa.statespace.kalman_smoother import KalmanSmoother

        k = KalmanSmoother(1, p, k_posdef=2)
        k.bind(np.where(mask, y, np.nan)[:, None])
        k.initialize_known(a, prior)
        k.design = x[:n].T[None, :, :]
        k.transition = t
        k.obs_cov = np.array([[r]])
        k.selection = shocks
        k.state_cov = np.eye(2)
        ref = k.smooth()
        suite.run(
            ["::kalman"],
            setup,
            [
                ("f.log_likelihood", ref.llf_obs.sum()),
                ("f.filtered", ref.filtered_state.T),
                ("s.means", ref.smoothed_state.T),
                ("s.covariance 1", ref.smoothed_state_cov[:, :, 1]),
            ],
        )
    if use_r:
        ref = suite.r_values(
            [
                """local({
                m=list(T=matrix(1),V=matrix(0.1),h=0.5,Z=1,P=matrix(1),a=0,Pn=matrix(1))
                y=c(1,2,3,5,4,6)
                s=KalmanSmooth(y,m)
                c(KalmanRun(y,m)$states,s$smooth,s$var)
                })"""
            ]
        )
        suite.run(
            ["::methods"],
            "my f = [1,2,3,5,4,6].local_level 0 1 0.1 0.5\nmy s = f.smooth\n",
            [
                ("f.filtered", np.array(ref[:6])[:, None]),
                ("s.signal", ref[6:12]),
                ("s.signal_variance", ref[12:]),
            ],
        )
