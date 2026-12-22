use super::{RunError, close, execute, roots};

#[test]
fn count_models_use_the_same_probability_and_likelihood_interfaces() {
    close(
        r#"use std::stats::methods::*
use std::stats::count_fitting::*
my x = [0,8,4,1,6,1]
my pois = x.fit_poisson
my nb = x.fit_negative_binomial
my bin = x.fit_binomial 8
my geom = x.fit_geometric
my tail model = model.above 4
pois.parameters[0]
pois.log_likelihood
pois.pmf 4
tail pois
nb.parameters[0]
nb.parameters[1]
nb.log_likelihood
nb.cdf 4
tail nb
nb.ppf 0.95
nb.interval(0.9).upper
nb.between 3 4
nb.summary.aic
bin.log_likelihood
bin.parameters[0]
geom.log_likelihood
geom.pmf 4
([pois.aic,nb.aic].akaike_weights).sum"#,
        &[
            20. / 6.,
            -16.282451858584576,
            0.18350819623072226,
            0.2435058118584709,
            1.4228215530033572,
            0.2991537464624601,
            -13.967400034563726,
            0.7265253554028079,
            0.27347464459719206,
            10.,
            10.,
            0.09421642988421917,
            31.93480006912745,
            -20.861693932009,
            20. / 48.,
            -14.045307702110383,
            0.08079872230287133,
            1.,
        ],
    );
}

#[test]
fn flags_and_aggregate_trials_retain_the_individual_bernoulli_likelihood() {
    close(
        r#"use std::stats::methods::*
my hits = [true,false,true,true,false]
my a = hits.fit_bernoulli
my b = (counted_trials 3 5).fit_bernoulli
my c = [3].fit_binomial 5
a.sample_count
a.log_likelihood
b.log_likelihood
c.sample_count
c.log_likelihood
a.pmf 1
c.pmf 3"#,
        &[
            5.,
            -3.365058335046282,
            -3.365058335046282,
            1.,
            0.3456f64.ln(),
            0.6,
            0.3456,
        ],
    );
}

#[test]
fn categorical_parameters_follow_levels_and_leave_one_probability_dependent() {
    assert_eq!(
        roots(
            r#"use std::stats::methods::*
my x = ["西","東","西","南"].fit_categorical
x.names
x.parameters
x.parameter_count
x.ppf 0.5
x.ppf 0.6
x.ppf 0.8
["only"].fit_categorical.parameter_count"#,
        ),
        [
            r#"["西", "東", "南"]"#,
            "[0.5, 0.25, 0.25]",
            "2",
            "0",
            "1",
            "2",
            "0"
        ]
    );
}

#[test]
fn degenerate_counts_are_point_masses_including_zero_trials() {
    close(
        r#"use std::stats::methods::*
use std::stats::dist::*
my x = [0,0,0]
dbinom 0 0.3 0
dbinom 0 0.3 1
x.fit_poisson.pmf 0
x.fit_geometric.pmf 0
(x.fit_binomial 8).log_likelihood
([8,8].fit_binomial 8).pmf 8
[true,true].fit_bernoulli.log_likelihood
[false].fit_bernoulli.pmf 0"#,
        &[1., 0., 1., 1., 0., 1., 0., 1.],
    );
}

#[test]
fn large_sizes_keep_the_centered_log_mass_and_the_small_failure_probability() {
    // Direct log-gamma differences and a size score solved at 100 digits.
    close(
        r#"use std::stats::methods::*
use std::stats::dist::*
my x = [9007199254740992,9007199254740991,9007199254740992,9007199254740992]
my bin = x.fit_binomial 9007199254740992
my near = [999998999999,1000000999999].fit_negative_binomial
dbinom 1000000000000 0.5 500000000000
dnbinom 1e10 0.5 10000000000
bin.pmf 9007199254740991
bin.cdf 9007199254740991
near.parameters[0]
near.log_likelihood
near.pmf 1000000999999"#,
        &[
            7.978845608026659e-7,
            2.8209479177035198e-6,
            0.19470019576785122,
            0.22119921692859512,
            9.999999999973333e23,
            -30.46889818233773,
            2.419706438622688e-7,
        ],
    );
}

#[test]
fn impossible_trials_and_missing_finite_overdispersion_are_reported() {
    for (call, reason) in [
        ("fit_poisson []", "empty sample"),
        ("fit_categorical []", "empty categorical"),
        ("fit_bernoulli 4 3", "invalid success"),
        ("fit_binomial 3 [1,4]", "expected a count"),
        ("fit_binomial 0 [0,0]", "positive parameter"),
        ("fit_geometric [0,-1]", "expected a count"),
        ("fit_poisson [9007199254740993]", "expected a count"),
        ("fit_negative_binomial [0,2]", "variance above mean"),
        ("fit_negative_binomial [4,4,4]", "variance above mean"),
    ] {
        let source = format!("use std::stats::count_fitting::*\n({call}).summary");
        let outcome = execute(&source, &mut Vec::new());
        assert!(
            matches!(&outcome, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {outcome:?}"
        );
    }
}
