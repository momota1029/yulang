"""Right censoring, competing risks and regression on time to event."""

from itertools import combinations

import numpy as np
from scipy import stats


def concordance_pairs(suite):
    rng = np.random.default_rng(712)
    for n in [6, 17, 55, 101]:
        x = rng.integers(0, 11, n)
        flag = rng.integers(0, 2, n).astype(bool)
        scores = rng.integers(-3, 5, n)
        same = diff = ties = 0
        # Enumerate pairs without sorting or maintaining a risk table.
        for i, j in combinations(range(n), 2):
            if x[i] == x[j] and flag[i] == flag[j]:
                continue
            if x[i] > x[j] or (x[i] == x[j] and flag[j]):
                i, j = j, i
            if not flag[i]:
                continue
            if scores[i] == scores[j]:
                ties += 1
            elif scores[i] > scores[j]:
                same += 1
            else:
                diff += 1
        total = same + diff + ties
        if not total:
            raise AssertionError("reference fixture has no usable pair")
        expected = (same + ties / 2) / total
        setup = f"""
my x = {x.tolist()}
my flag = {str(flag.tolist()).lower()}
my score = {scores.tolist()}
my c = concordance x flag score
"""
        suite.run(
            ["::survival"],
            setup,
            [
                ("c.concordant", same),
                ("c.discordant", diff),
                ("c.tied", ties),
                ("c.comparable", total),
                ("c.estimate", expected),
                (f"concordance_index x flag {(-scores).tolist()}", 1 - expected),
            ],
        )


def right_censoring(suite):
    for times, codes, risk, tau in [
        ([1, 2, 2, 3, 5], [1, 2, 0, 1, 0], [4, 3, 3, 1, 0], 4),
        (
            [2, 8, 1, 9, 5, 2, 9, 8, 4, 1, 1, 7, 7, 8, 2],
            [1, 2, 1, 0, 1, 0, 0, 2, 0, 1, 0, 2, 1, 1, 0],
            [2, 1, 4, 0, 3, 4, 1, 2, 2, 2, 2, 1, 5, 3, 5],
            8.5,
        ),
        (
            [0, 1, 3, 5, 6, 8, 4, 5, 5, 6],
            [1, 0, 2, 2, 1, 0, 2, 0, 1, 0],
            [1, 4, 2, 3, 4, 0, 2, 3, 5, 2],
            5,
        ),
    ]:

        def vec(seq):
            return f"c({','.join(map(str, seq))})"

        script = f"""local({{
            suppressPackageStartupMessages(library(survival))
            t={vec(times)}
            code={vec(codes)}
            score={vec(risk)}
            event=code>0
            z=survfit(Surv(t,event)~1,conf.type="log-log",conf.int=0.9)
            a=survfit(Surv(t,factor(code))~1)
            r=summary(z,rmean={tau})$table
            m=concordance(Surv(t,event)~score,reverse=TRUE)
            c(z$time,z$n.risk,z$n.event,z$surv,z$cumhaz,summary(z,censored=TRUE)$std.err,
              z$lower,z$upper,a$pstate[,2],a$pstate[,3],r["rmean"],r["se(rmean)"],
              m$concordance,m$count[1:3])
        }})"""
        values = suite.r_values([script])
        table = np.asarray(values[:-6]).reshape(10, -1)
        area, se, c, same, diff, tied = values[-6:]
        flag = [code > 0 for code in codes]
        setup = f"""
my times = {times}
my flags = {str(flag).lower()}
my codes = {codes}
my fit = kaplan_meier times flags
my ci = survival_interval 0.9 fit
my area = rmst_interval 0.9 {tau} fit
my c = concordance times flags {risk}
my a = cumulative_incidence 1 times codes
my b = cumulative_incidence 2 times codes
my curve = as_survival_curve fit
"""
        names = [
            "fit.times",
            "fit.risk",
            "fit.events",
            "fit.survival",
            "fit.nelson_aalen",
            "ci.stderr",
            "ci.lower",
            "ci.upper",
            "a.incidence",
            "b.incidence",
        ]
        half = stats.norm.ppf(0.95) * se
        cases = list(zip(names, table, strict=True)) + [
            (f"restricted_mean {tau} curve", area),
            ("area.estimate", area),
            ("area.stderr", se),
            ("area.lower", area - half),
            ("area.upper", area + half),
            ("c.estimate", c),
            ("c.concordant", same),
            ("c.discordant", diff),
            ("c.tied", tied),
            ("survival_values curve fit.times", table[3]),
            (f"at_risk fit {tau}", np.sum(np.asarray(times) >= tau)),
            (f"cumulative_hazard_at fit {tau}", table[4][table[0] <= tau][-1]),
        ]
        suite.run(["::survival"], setup, cases)
