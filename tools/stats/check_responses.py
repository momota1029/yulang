"""Count, exposure and grouped binary data share a row selection with the predictors."""

import ast
import json
import subprocess
import tempfile

import numpy as np

# Four cells, each replicated. Some extra rows lack a response, a predictor
# or a denominator. No factor level may be learned from those rows.
TABLE = [
    ["hits", "x", "group", "hours", "trials"],
    ["NA", "1", "absent", "4", "12"],
    ["2.0", "0", "B", "0.5", "11"],
    ["6e0", "1", "B", "2", "15"],
    ["1", "0", "A", "1", "10"],
    ["17", "NA", "A", "29", "20"],
    ["8", "1", "A", "1", "11"],
    ["3", "0", "B", "1.5", "9"],
    ["4", "1", "B", "3", "9"],
    ["5", "0", "A", "1.5", "8"],
    ["3", "1", "A", "3", "11"],
    ["7", "2", "NA", "1", "10"],
    ["8", "2", "absent", "", "NA"],
]
TEST = [
    ["hours", "group", "x"],
    ["5", "A", "1"],
    ["", "B", "0"],
    ["3", "B", "0"],
    ["1", "A", "NA"],
    ["1", "B", "1"],
    ["2.5", "A", "0"],
]
SETUP = f"""
my t = {json.dumps(TABLE)}
my next_table = {json.dumps(TEST)}
my u = t.take_rows [0,1,2,3,4,5,6,7,8,9,10]
my counts = (u.count_frame 0 [1] [2]).interact 1 2
my rates = (t.exposure_frame 0 3 [1] [2]).interact 1 2
my trials = (t.trial_frame 0 4 [1] [2]).interact 1 2
my m = counts.fit (poisson_glm 60)
my r = rates.fit (poisson_exposure 60)
my b = trials.fit (binomial_glm 60)
my p = rates.predict_on r next_table
my a = rates.aligned r.fitted
"""


def discrete_frames(suite):
    # With an interaction the MLE within each cell is total successes
    # divided by observations, time at risk, or total trials respectively.
    y = np.array([2, 6, 1, 8, 3, 4, 5, 3])
    time = np.array([0.5, 2, 1, 1, 1.5, 3, 1.5, 3])
    n = np.array([11, 15, 10, 11, 9, 9, 8, 11])
    design = np.array([[1, 0, 0, 0], [1, 1, 0, 0], [1, 0, 1, 0], [1, 1, 1, 1]])
    keep = [1, 2, 3, 5, 6, 7, 8, 9]
    sums = y[:4] + y[4:]
    rates = sums / (time[:4] + time[4:])
    probs = sums / (n[:4] + n[4:])
    preds = rates[[3, 0, 1, 2]] * [5, 3, 1, 2.5]
    aligned = np.zeros(len(TABLE) - 1)
    aligned[keep] = np.tile(rates, 2) * time
    cases = [
        ("counts.total", 11),
        ("counts.indices", keep),
        ("rates.indices", keep),
        ("trials.indices", keep),
        ("counts.y", y),
        ("rates.y", y),
        ("trials.y", y),
        ("rates.exposure", time),
        ("trials.trials", n),
        ("counts.rows", np.tile(design[:, 1:], (2, 1))),
        ("rates.design.width", 3),
        ("trials.design.width", 3),
        ("m.coefficients", np.linalg.solve(design, np.log(sums / 2))),
        ("m.fitted", np.tile(sums / 2, 2)),
        ("r.coefficients", np.linalg.solve(design, np.log(rates))),
        ("r.fitted", aligned[keep]),
        ("b.coefficients", np.linalg.solve(design, np.log(probs / (1 - probs)))),
        ("b.fitted", np.tile(probs, 2)),
        ("p.indices", [0, 2, 4, 5]),
        ("p.values", preds),
        ("(rates.transform next_table).exposure", [5, 3, 1, 2.5]),
        ("(counts.predict_on m next_table).indices", [0, 1, 2, 4, 5]),
        ("(trials.predict_on b next_table).values", probs[[3, 0, 0, 1, 2]]),
        ("a.values", aligned),
        ("a.missing_count", 4),
        ("a.observed", aligned[keep]),
        ("(trials.aligned b.fitted).missing_count", 4),
        ("(counts.aligned m.fitted).missing_count", 3),
        ("(t.count_column_at 0).missing_count", 1),
        ("(t.integer_column_at 1).missing_count", 1),
    ]
    suite.run(["::methods", "::glm"], SETUP, cases)
    typed = f"""
my t = typed_frame [int_type,int_type,str_type,float_type,int_type] {json.dumps(TABLE)}
my test = typed_frame [float_type,str_type,int_type] {json.dumps(TEST)}
my u = t.take_rows [0,1,2,3,4,5,6,7,8,9,10]
my counts = (u.count_sample 0 [1] [2]).interact 1 2
my rates = (t.exposure_sample 0 3 [1] [2]).interact 1 2
my trials = (t.trial_sample 0 4 [1] [2]).interact 1 2
my m = counts.fit (poisson_glm 60)
my r = rates.fit (poisson_exposure 60)
my b = trials.fit (binomial_glm 60)
my p = test.predict_with_exposure r rates
"""
    suite.run(
        ["::dataframe", "::frame_model", "::frame_responses", "::glm"],
        typed,
        [
            ("counts.indices", keep),
            ("rates.indices", keep),
            ("trials.indices", keep),
            ("counts.y", y),
            ("trials.trials", n),
            ("rates.exposure", time),
            ("m.fitted", np.tile(sums / 2, 2)),
            ("r.fitted", aligned[keep]),
            ("b.fitted", np.tile(probs, 2)),
            ("p.indices", [0, 2, 4, 5]),
            ("p.values", preds),
            ("(test.exposures_for rates).exposure", [5, 3, 1, 2.5]),
            ("(test.predict_using m counts.design).indices", [0, 1, 2, 4, 5]),
            ("(test.predict_using b trials.design).values", probs[[3, 0, 0, 1, 2]]),
            ("(rates.aligned r.fitted).values", aligned),
        ],
    )


def r_discrete_frames(suite):
    # Compare a nonsaturated design and specify the treatment base explicitly.
    rows = [TABLE[i] for i in [2, 3, 4, 6, 7, 8, 9, 10]]
    columns = ", ".join(
        f"{name}=c({','.join(json.dumps(v) if name == 'group' else v for v in col)})"
        for name, col in zip(TABLE[0], zip(*rows, strict=True), strict=True)
    )
    ref = suite.r_values(
        [
            f"""local({{
                d=data.frame({columns})
                d$group=factor(d$group,levels=c('B','A'))
                a=glm(hits~x+group+offset(log(hours)),d,family=poisson())
                b=glm(cbind(hits,trials-hits)~x+group,d,family=binomial(link='probit'),
                      control=glm.control(epsilon=1e-13))
                c(coef(a),fitted(a),logLik(a),coef(b),fitted(b),logLik(b))
            }})"""
        ]
    )
    checks = [
        ("r.coefficients", ref[:3]),
        ("r.fitted", ref[3:11]),
        ("r.log_likelihood", ref[11]),
        ("b.coefficients", ref[12:15]),
        ("b.fitted", ref[15:23]),
        ("b.log_likelihood", ref[23]),
    ]
    table = json.dumps(TABLE)
    suite.run(
        ["::responses", "::glm"],
        f"""
my t = {table}
my r = fit_rates (poisson_exposure 60) (exposure_frame 0 3 [1] [2] t)
my b = fit_trials (binomial_probit 60) (trial_frame 0 4 [1] [2] t)
""",
        checks,
        atol=3e-8,
        rtol=3e-8,
    )
    suite.run(
        ["::dataframe", "::frame_responses", "::glm"],
        f"""
my t = typed_frame [int_type,int_type,str_type,float_type,int_type] {table}
my r = (t.exposure_sample 0 3 [1] [2]).fit (poisson_exposure 60)
my b = (t.trial_sample 0 4 [1] [2]).fit (binomial_probit 60)
""",
        checks,
        atol=3e-8,
        rtol=3e-8,
    )


def label_frames(suite):
    # Every response is represented at each value of x. A multinomial
    # logit with two support points fits the empirical proportions exactly.
    program = """
my data = [["x","label"],["0","B"],["0",""],["0","A"],["0","A"],["0","C"],
           ["NA","Z"],["1","A"],["1","B"],["1","C"],["1","C"],["2","NA"]]
my s = data.label_frame 1 [0] []
my t = [["x"],["0"],["NA"],["1"]]
my natural = s.fit (multinomial_logit 100)
my m = s.fit_in [1,0,2] (multinomial_logit 100)
my ordered = s.fit_in [2,0,1] (ordinal_logit 100)
my q = s.probabilities_on ordered t
"""
    p = np.array([[0.25, 0.50, 0.25], [0.25, 0.25, 0.50]])
    # The cumulative odds ratio is constant at both thresholds,
    # so this ordinal model also fits the observed cell proportions.
    suite.run(
        ["::methods", "::categorical"],
        program,
        [
            ("s.y", [0, 1, 1, 2, 1, 0, 2, 2]),
            ("s.indices", [0, 2, 3, 4, 6, 7, 8, 9]),
            ("m.levels", [1, 0, 2]),
            ("(s.probabilities_on natural t).values", p),
            ("(s.probabilities_on m t).values", p[:, [1, 0, 2]]),
            ("(s.predict_on m t).ids", [1, 2]),
            ("q.indices", [0, 2]),
            ("q.values", p[:, [2, 0, 1]]),
            ("(s.predict_on ordered t).ids", [1, 2]),
            ("ordered.coefficients", [-np.log(3), -np.log(3), 0]),
        ],
        atol=2e-8,
        rtol=2e-8,
    )
    typed = """
my x = opt_int_column "x" [just 0,just 0,just 0,just 0,just 0,nil,just 1,just 1,just 1,just 1,just 2]
my y = opt_str_column "label" [just "B",nil,just "A",just "A",just "C",just "Z",just "A",just "B",just "C",just "C",nil]
my s = (dataframe [x,y]).label_sample 1 [0] []
my t = dataframe [opt_int_column "x" [just 0,nil,just 1]]
my m = s.fit_in [1,0,2] (multinomial_logit 100)
my ordered = s.fit_in [2,0,1] (ordinal_logit 100)
"""
    suite.run(
        ["::dataframe", "::frame_responses", "::categorical"],
        typed,
        [
            ("s.indices", [0, 2, 3, 4, 6, 7, 8, 9]),
            ("(t.predict_probabilities m s).values", p[:, [1, 0, 2]]),
            ("(t.predict_labels m s).ids", [1, 2]),
            ("(t.predict_probabilities ordered s).values", p[:, [2, 0, 1]]),
            ("(t.predict_labels ordered s).ids", [1, 2]),
        ],
        atol=2e-8,
        rtol=2e-8,
    )


def r_csv_responses(suite):
    """Read real CSV files, including a prediction table with rows and headers reversed."""
    script = r"""
a <- as.data.frame(datasets::UCBAdmissions)
d <- subset(a,Admit=='Admitted',select=c(Gender,Dept,Freq))
d$n <- d$Freq + a$Freq[a$Admit=='Rejected']
write.csv(d,'ucb.csv',row.names=FALSE)
b <- glm(cbind(Freq,n-Freq)~Gender+Dept,d,family=binomial(),control=glm.control(epsilon=1e-13))
p <- predict(b,d[12:1,],type='response')
d <- datasets::InsectSprays
write.csv(d,'sprays.csv',row.names=FALSE)
m <- glm(count~spray,d,family=poisson(),control=glm.control(epsilon=1e-13))
stopifnot(b$converged,m$converged)
cat(sprintf('%.17g',c(coef(b),fitted(b),deviance(b),logLik(b),p,
                     coef(m),fitted(m),deviance(m),logLik(m))),sep='\n')
"""
    loader = """
use std::stats::glm::*
my load name =
    my path = std::text::path::of_bytes: std::text::str::to_bytes name
    std::io::file::read_text path
"""
    raw = """
use std::stats::methods::*
use std::stats::table::*
my t = delimited ",": load "ucb.csv"
my s = t.trial_frame 2 3 [] [0,1]
my b = s.fit (binomial_glm 80)
my new = (t.select_columns_at [1,0]).take_rows [11,10,9,8,7,6,5,4,3,2,1,0]
my p = (s.predict_on b new).values
my sprays = delimited ",": load "sprays.csv"
my m = (sprays.count_frame 0 [] [1]).fit (poisson_glm 80)
"""
    typed = """
use std::stats::dataframe::*
use std::stats::frame_model::*
use std::stats::frame_responses::*
my t = delimited_frame "," [str_type,str_type,int_type,int_type]: load "ucb.csv"
my s = t.trial_sample 2 3 [] [0,1]
my b = s.fit (binomial_glm 80)
my new = (t.select_columns_at [1,0]).take_rows [11,10,9,8,7,6,5,4,3,2,1,0]
my p = (new.predict_using b s.design).values
my sprays = delimited_frame "," [int_type,str_type]: load "sprays.csv"
my m = (sprays.count_sample 0 [] [1]).fit (poisson_glm 80)
"""
    report = """
say b.coefficients
say b.fitted
say b.deviance
say b.log_likelihood
say p
say m.coefficients
say m.fitted
say m.deviance
say m.log_likelihood
"""
    with tempfile.TemporaryDirectory() as tmp:
        values = subprocess.check_output(
            ["Rscript", "--vanilla", "-e", script], cwd=tmp, text=True, timeout=30
        )
        outputs = [
            subprocess.check_output(
                [suite.binary, "run"], input=loader + program + report, cwd=tmp, text=True, timeout=60
            )
            for program in (raw, typed)
        ]
    ref = np.array([float(v) for v in values.splitlines()])
    assert ref.shape == (113,)
    expected = [
        ref[:7],
        ref[7:19],
        ref[19],
        ref[20],
        ref[21:33],
        ref[33:39],
        ref[39:111],
        ref[111],
        ref[112],
    ]
    for observed in outputs:
        for line, want in zip(observed.splitlines(), expected, strict=True):
            value = ast.literal_eval(line)
            assert np.shape(value) == np.shape(want)
            np.testing.assert_allclose(value, want, atol=2e-12, rtol=2e-10)
            suite.count += 1
