use super::{RunError, close, execute};

#[test]
fn white_does_not_count_a_squared_dummy_twice() {
    close(
        r#"use std::stats::methods::*
my x = [[0],[0],[0],[0],[1],[1],[1],[1]]
my e = [-3,-2,1,4,-1,2,-1,0]
my a = x.white_test e
my b = x.breusch_pagan e
a.df
a.residual_df
a.statistic-b.statistic
a.f_statistic-b.f_statistic
my scaled = e.map: \r -> 1.0e220*r
(x.white_test scaled).statistic-a.statistic
my test = e.arch_test 2
my adjusted = e.arch_lm 2 1
adjusted.statistic/test.statistic
test.f_statistic-adjusted.f_statistic"#,
        &[1., 6., 0., 0., 0., 5. / 6., 0.],
    );
}

#[test]
fn lag_and_break_tests_use_declared_order_and_both_intercepts() {
    close(
        r#"use std::stats::methods::*
my y = [0,4,3,5,4,8,10,1,1,1,0,3,1,4,3,8,2,4,7,9,2,1]
my x = [1,2,7,2,4,2,5,2,7,9,9,1,7,5,0,8,1,2,4,2,1,2]
my rows = x.map: \v -> [v]
my a = x.granger_test 2 y
a.df1
a.df2
a.p_value-(x.granger_lags 3 y).p_value[1]
(rows.breusch_godfrey 2 y).residual_df
(rows.reset_test 3 y).df1
my b = rows.chow_test 11 y
b.df1
b.df2
b.before[0]+b.difference[0]-b.after[0]
my g = rows.goldfeld_quandt 8 10 y
g.df1
g.df2
g.increasing+g.decreasing"#,
        &[2., 15., 0., 18., 2., 2., 18., 0., 10., 6., 1.],
    );
}

#[test]
fn invalid_breaks_unidentified_variances_and_excessive_lags_are_rejected() {
    for (call, reason) in [
        (
            "breusch_pagan [[1],[1],[1]] [0,1,2]",
            "no variance predictors",
        ),
        ("white_test [[0],[1],[2]] [0,1,2]", "no auxiliary"),
        ("arch_lm 1 8 [0,1,3,4]", "ARCH adjustment"),
        (
            "breusch_godfrey 0 [[1],[2]] [1,2]",
            "serial correlation lag",
        ),
        ("granger_test 1 [0,1,3,4] [1,2,3,8]", "Granger lag"),
        ("reset_test 1 [[1],[2]] [1,2]", "RESET degree"),
        (
            "goldfeld_quandt 2 1 [[1],[2],[3]] [0,1,2]",
            "variance split",
        ),
        ("chow_test 0 [[1],[2]] [1,2]", "break index"),
    ] {
        let src = format!("use std::stats::model_tests::*\n{call}");
        let result = execute(&src, &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {result:?}"
        );
    }
}

#[test]
fn importing_file_io_keeps_the_residual_sum_of_squares_numeric() {
    close(
        r#"use std::stats::methods::*
my load path = std::io::file::read_text path
my x = [[0],[0],[0],[0],[1],[1],[1],[1]]
(x.white_test [-3,-2,1,4,-1,2,-1,0]).df"#,
        &[1.],
    );
}
