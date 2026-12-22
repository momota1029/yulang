use super::{RunError, close, execute, roots};

#[test]
fn continued_chains_preserve_every_draw_and_the_random_stream() {
    assert_eq!(
        roots(
            r#"use std::stats::methods::*
my target(x: list float) = -0.5*(x[0]*x[0]+x[1]*x[1])
my gradient(x: list float) = [-x[0],-x[1]]
my start = [1,0]
my random initial seed warmup n = initial.metropolis seed warmup n [1.2,1.2] target
my hamilton initial seed warmup n = initial.hmc seed warmup n 0.3 5 target gradient
my same(rows: list (list float), joined: list (list float)) =
    my $ok = true
    for i in 0..<100:
        for j in 0..<2:
            if not (rows[i][j] == joined[i][j]): &ok = false
    $ok
my a = random start 19 10 100
my b = hamilton start 20 10 100
my c = random start 19 10 40
my d = random c.final_state c.seed 0 60
my e = hamilton start 20 10 40
my f = hamilton e.final_state e.seed 0 60
same a.samples (c.samples+d.samples)
same b.samples (e.samples+f.samples)
a.seed == d.seed
b.seed == f.seed
[a.accepted,b.accepted,a.warmup_accepted,b.warmup_accepted]"#
        ),
        ["true", "true", "true", "true", "[43, 99, 5, 10]"]
    );
}

#[test]
fn interval_ties_reversibility_and_rejected_divergences() {
    close(
        r#"use std::stats::mcmc::*
my a = shortest_interval 0.5 [10,2,3,11]
a.lower
a.upper
my gradient(x: list float) = [-x[0]]
my m = leapfrog 0.1 12 gradient [1] [0.2]
my reverse = leapfrog 0.1 12 gradient m.position [-m.momentum[0]]
reverse.position[0]
reverse.momentum[0]
my target(x: list float) = -0.5*x[0]*x[0]
my chain = hmc 42 3 10 10 3 target gradient [1.0]
chain.divergences
chain.warmup_divergences
chain.acceptance
(chain.trace 0)[9]
chain.log_values[9]"#,
        &[2., 3., 1., -0.2, 10., 3., 0., 1., -0.5],
    );
}

#[test]
fn chain_diagnostics_and_samplers_validate_inputs() {
    for (call, reason) in [
        ("rhat [[0,1,2,3]]", "multiple chains"),
        ("rhat [[1,1,1,1],[3,3,3,3]]", "within-chain"),
        ("bulk_ess [[1,2,3,4,5]]", "ten draws"),
        ("tail_ess [[1,2,3,4],[2,3,4]]", "ragged"),
        ("quantile_ess 0 [[1,2,3,4]]", "interior probability"),
        ("metropolis 1 0 10 [0] f x", "proposal scale"),
        ("metropolis 1 0 10 [1] f [0.0]", "initial log"),
        ("hmc 1 0 2 0.1 0 f g x", "empty trajectory"),
        ("hmc 1 0 2 0.1 2 f g x", "unequal"),
        ("(metropolis 1 0 10 [1] f x).trace 1", "out of bounds"),
    ] {
        let src = format!(
            "use std::stats::mcmc::*\nmy f(x: list float) = -1.0/x[0]\nmy g(x: list float) = [1.0,1.0]\nmy x = [1.0]\n{call}"
        );
        let result = execute(&src, &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {result:?}"
        );
    }
}
