use super::{aborts, roots};

#[test]
fn fill_uses_training_constants_in_fitted_order_or_original_test_order() {
    let source = r#"use std::stats::*
use std::stats::dataframe::*
use std::stats::methods::*
use std::stats::table::*
use std::stats::missing::*

my raw = delimited "," "tag,x,y\na,1,2\nb,3,NA\nc,NA,6\nd,8,8"
my train = typed_frame [str_type,int_type,float_type] raw
my fit = train.fit_imputer_at median [1,2]
my fit2 = raw.fit_imputer_at median [1,2]
my future = delimited "," "y,x,tag\nNA,1,k\n41,NA,l\nNA,NA,m"
my test = typed_frame [int_type,float_type,str_type] future
my out = test.imputed fit
fit.names
fit.fill
test.imputed_rows fit
test.imputed_rows fit2
impute_rows fit future
out.names
out.schema == [float_type,float_type,str_type]
(out.strings 2).options
(out.floats 0).required
(out.floats 1).required
(test.ints 0).options
(test.take_rows []).imputed_rows fit
((test.take_rows []).imputed fit).schema == out.schema"#;
    assert_eq!(
        roots(source),
        [
            r#"["x", "y"]"#,
            "[3.0, 6.0]",
            "[[1.0, 6.0], [3.0, 41.0], [3.0, 6.0]]",
            "[[1.0, 6.0], [3.0, 41.0], [3.0, 6.0]]",
            "[[1.0, 6.0], [3.0, 41.0], [3.0, 6.0]]",
            r#"["y", "x", "tag"]"#,
            "true",
            r#"[opt::just "k", opt::just "l", opt::just "m"]"#,
            "[6.0, 41.0, 6.0]",
            "[1.0, 3.0, 3.0]",
            "[opt::nil, opt::just 41, opt::nil]",
            "[]",
            "true",
        ]
    );
}

#[test]
fn intersections_for_pairs_do_not_require_every_column_to_be_observed() {
    let source = r#"use std::stats::dataframe::*
use std::stats::methods::*
my x = opt_int_column "x" [just 1,just 2,nil,just 4,nil]
my y = masked_float_column "y" [2.0,4.0,6.0,8.0,999.0] [true,true,true,true,false]
my z = opt_int_column "z" [nil,just 1,just 4,just 0,nil]
my d = dataframe [x,y,z]
my block = d.numeric_columns_at [0,1,2]
my complete = d.complete_rows_at [2,0,1]
block.pairwise_pearson.n
block.pairwise_covariance.n
block.pairwise_pearson.present[0][1]
complete.indices
complete.rows
((d.take_rows [0,4]).complete_rows_at [0,2]).rows
((d.take_rows []).complete_rows_at [2,1]).indices"#;
    assert_eq!(
        roots(source),
        [
            "[[3, 3, 2], [3, 4, 3], [2, 3, 3]]",
            "[[3, 3, 2], [3, 4, 3], [2, 3, 3]]",
            "true",
            "[1, 3]",
            "[[1.0, 2.0, 4.0], [0.0, 4.0, 8.0]]",
            "[]",
            "[]",
        ]
    );
}

#[test]
fn fit_and_application_reject_empty_observations_and_incompatible_columns() {
    aborts(
        r#"use std::stats::*
my d = dataframe [opt_float_column "x" [nil,nil],str_column "g" ["a","b"]]"#,
        &[
            ("d.fit_imputer_at mean [0]", "no observations in x"),
            (
                "d.numeric_columns_at [1]",
                "expected a numeric column for g",
            ),
            (r#"d.imputed {names:["z"],fill:[2.0]}"#, "unknown column z"),
            (
                r#"d.imputed {names:["x","x"],fill:[1.0,2.0]}"#,
                "repeated column index",
            ),
            (
                r#"d.imputed_rows {names:["x"],fill:[1.0,2.0]}"#,
                "unequal column lengths",
            ),
        ],
    );
}
