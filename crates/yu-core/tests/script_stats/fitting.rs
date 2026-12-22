use super::{RunError, close, execute, roots};

#[test]
fn estimated_models_share_the_density_and_information_interfaces() {
    close(
        r#"use std::stats::methods::*
use std::stats::fitting::*
my data = [0.6,0.9,1.5,2.8,6.5,5.0,4.7]
my model = data.fit_gamma
my w = data.fit_weibull
my back d = d.cdf (d.ppf 0.95)
model.parameters[0]
model.parameters[1]
model.log_likelihood
model.aic
model.summary.bic
model.aicc
w.parameters[0]
w.parameters[1]
back model
back w
(model.truncated 0 3).cdf 3
model.between 0 (model.ppf 0.6)
([model.aic,w.aic].akaike_weights).sum
(data.ks_statistic model)"#,
        &[
            1.7625354042935348,
            0.5608067195479429,
            -14.445888847085015,
            32.89177769417003,
            32.78359799228065,
            35.89177769417003,
            1.459296321451233,
            3.4707716222186002,
            0.95,
            0.95,
            1.0,
            0.6,
            1.0,
            0.221808287337316,
        ],
    );
}

#[test]
fn a_user_fit_chooses_its_parameter_count_and_can_be_compared_on_the_log_scale() {
    close(
        r#"use std::stats::methods::*
use std::stats::fitting::*
struct custom {n:int, k:int, ll:float} with:
    impl LikelihoodFit:
        pub m.sample_count = m.n
        pub m.parameter_count = m.k
        pub m.maximized_loglik = m.ll
my a = custom {n:20,k:3,ll:-10}
my w = [5000.0,5002.0,5000.0].akaike_weights
a.aic
a.bic
a.aicc
w[1]"#,
        &[
            26.,
            20. + 3. * 20f64.ln(),
            27.5,
            1. / (2. * 1f64.exp() + 1.),
        ],
    );
}

#[test]
fn tiny_adjacent_differences_survive_the_likelihood_equations() {
    // Root of the two beta scores and the gamma shape score at 100 digits.
    close(
        r#"use std::stats::fitting::*
my x = [1.0,1.0000000000000002]
my b = fit_beta [0.25,0.25000000000000006]
(fit_gamma x).parameters[0]
(fit_inverse_gamma x).parameters[0]
b.parameters[0]
b.parameters[1]
b.log_likelihood
(fit_lognormal [1e200,1.0000000000000001e200]).parameters[1]"#,
        &[
            8.11296384146067e31,
            8.11296384146067e31,
            6.084722881095502e31,
            1.8254168643286503e32,
            73.40831279518464,
            8.498207885068273e-17,
        ],
    );
}

#[test]
fn bootstrap_refits_each_sample_and_keeps_the_seed_and_the_ties() {
    close(
        r#"use std::stats::methods::*
use std::stats::fitting::*
use std::stats::gof::*
my x = [0.6,0.9,1.5,2.8,6.5,5.0,4.7]
my a = x.parametric_gof 19 5 fit_exponential ks_statistic
my b = x.lilliefors 19 9
my tie _ _ = 2.0
my c = x.parametric_gof 19 5 fit_normal tie
a.statistic
a.values[0]
a.values[4]
a.seed
b.statistic
b.p_value
b.seed
c.p_value
c.extreme"#,
        &[
            0.20442473186219323,
            0.20912837319384447,
            0.24247689125712518,
            2116464979.,
            0.19203549356164823,
            0.8,
            1738489608.,
            1.,
            5.,
        ],
    );
    assert_eq!(
        roots(
            r#"use std::stats::methods::*
my m = [0,1,2].fit_normal
m.names
m.family
m.sample_count
m.parameter_count"#
        ),
        [r#"["mean", "sd"]"#, r#""normal""#, "3", "2"]
    );
}

#[test]
fn unsupported_samples_and_invalid_calibrations_fail_explicitly() {
    for (call, reason) in [
        ("(fit_gamma [3,3,3]).summary", "constant gamma"),
        ("(fit_beta [0.1,0.3,1]).summary", "beta fit"),
        ("(fit_weibull [0,1,2]).summary", "positive parameter"),
        ("(fit_exponential [0,-1,3]).summary", "negative waiting"),
        ("(fit_normal [2,2,2]).summary", "positive parameter"),
        ("aicc (fit_normal [1,2,3])", "AICc needs"),
        ("lilliefors 19 5 [1,2]", "at least three"),
        ("lilliefors 19 0 [1,2,3]", "simulation count"),
        (
            "parametric_gof 19 5 fit_uniform anderson_statistic [1,2,3]",
            "finite nonnegative",
        ),
    ] {
        let src = format!("use std::stats::fitting::*\nuse std::stats::gof::*\n{call}");
        let outcome = execute(&src, &mut Vec::new());
        assert!(
            matches!(&outcome,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {outcome:?}"
        );
    }
}
