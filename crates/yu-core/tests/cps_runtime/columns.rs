//! Ordered reads can share a traversal only across immutable inputs.
use super::*;

#[test]
fn boolean_columns_keep_their_type_and_the_absorbing_bit() {
    let report = check(
        r#"my xs = (0..<521).map: \i -> i < 517
my ys = xs.map: \b -> not b
my all = xs.fold true: \s b -> s and b
my any = ys.fold false: \s b -> s or b
say (all,any,xs[517],ys[516],ys[518])
say: xs.fold false: \s b -> s and b
say: ys.fold true: \s b -> s or b
say: builtin::length: [true]+xs+[false]"#,
        "(false, true, false, false, true)\nfalse\ntrue\n523\n",
    );
    assert!(report.grouped_steps >= 6 * 480);
}

#[test]
fn short_circuiting_a_boolean_fold_still_skips_a_late_abort() {
    check(
        r#"my test i =
    if i==500: builtin::abort "skipped"
    i<491
say: (0..<521).fold true: \ok i -> ok and test i"#,
        "false\n",
    );
}
