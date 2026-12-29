use super::{aborts, close, roots};

#[test]
fn count_and_trial_samples_use_different_masks_and_prediction_units() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_model::*
use std::stats::frame_responses::*
use std::stats::glm::*
my t = delimited_frame "," [int_type,float_type,int_type] "hits,x,n\n1,0,2\n1,1,3\nNA,2,6\n3,1,4\n5,0,NA"
my s = t.trial_sample 0 2 [1] []
my c = t.count_sample 0 [1] []
my b = s.fit (binomial_glm 60)
my m = c.fit (poisson_glm 60)
my test = dataframe [int_column "x" [0,1]]
my p = test.predict_using b s.design
my q = test.predict_using m c.design
s.trials[2]
s.indices[2]
c.indices[3]
p.values[0]
p.values[1]
q.values[0]
q.values[1]"#;
    // At x=1 the two complete trials have 4 successes out of 7.
    // The count regression also includes the final row with missing n.
    close(source, &[4., 3., 4., 0.5, 4. / 7., 3., 2.]);
}

#[test]
fn exposure_participates_in_level_selection_and_new_exposure_scales_the_prediction() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_responses::*
use std::stats::glm::*
my t = delimited_frame "," [int_type,int_type,str_type,float_type] "y,x,group,hours\n2,0,A,1\n3,0,B,2\n7,NA,A,100\n1,1,A,1\n5,1,B,1\n8,2,A,2\n8,2,B,1\n4,3,C,NA"
my s = t.exposure_sample 0 3 [1] [2]
my m = s.fit (poisson_exposure 60)
my test = delimited_frame "," [str_type,int_type,int_type] "group,hours,x\nA,3,1\nC,NA,2\nB,3,1"
my p = test.predict_with_exposure m s
s.total
s.indices[2]
s.y[2]
s.exposure[2]
s.design.width
builtin::length s.design.levels[0]
(test.exposures_for s).exposure[1]
p.indices[1]
p.values[0]
p.values[1]"#;
    close(source, &[8., 3., 1., 1., 2., 2., 3., 2., 6., 12.]);
}

#[test]
fn category_probabilities_follow_fitted_order_and_labels_follow_training_ids() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_responses::*
use std::stats::categorical::*
my t = delimited_frame "," [int_type,str_type] "x,label\n0,B\n0,\n0,A\n0,A\n0,C\nNA,Z\n1,A\n1,B\n1,C\n1,C\n2,NA"
my s = t.label_sample 1 [0] []
my m = s.fit_in [1,0,2] (multinomial_logit 100)
my test = dataframe [opt_int_column "x" [just 0,nil,just 1]]
my p = test.predict_labels m s
s.levels
s.indices
(test.predict_probabilities m s).levels
p.indices
p.ids
p.values"#;
    assert_eq!(
        roots(source),
        [
            r#"["B", "A", "C"]"#,
            "[0, 2, 3, 4, 6, 7, 8, 9]",
            r#"["A", "B", "C"]"#,
            "[0, 2]",
            "[1, 2]",
            r#"["A", "C"]"#,
        ]
    );
}

#[test]
fn validation_ignores_hidden_payloads_and_observes_present_invalid_values() {
    let prefix = r#"use std::stats::frame_responses::*
my y = masked_int_column "count" [2,-1,9007199254740992] [true,false,true]
my x = opt_float_column "x" [just 1.0,nil,just 3.0]
my d = dataframe [y,x]"#;
    assert_eq!(
        roots(&format!(
            "use std::stats::dataframe::*\n{prefix}\n(d.count_sample 0 [1] []).y"
        )),
        ["[2, 9007199254740992]"]
    );
    aborts(
        prefix,
        &[
            (
                r#"(d.with_column (int_column "count" [1,-1,1])).count_sample 0 [1] []"#,
                "count in 0..2^53",
            ),
            (
                r#"(d.with_column (int_column "count" [1,9007199254740993,1])).count_sample 0 [1] []"#,
                "count in 0..2^53",
            ),
            ("d.count_sample 1 [0] []", "wrong type for column"),
            (
                r#"(d.with_column (int_column "n" [3,0,1])).trial_sample 0 2 [1] []"#,
                "positive trial count at row 2",
            ),
            (
                r#"(d.with_column (int_column "n" [1,1,1])).trial_sample 0 2 [1] []"#,
                "invalid success",
            ),
            (
                r#"(d.with_column (int_column "time" [1,0,3])).exposure_sample 0 2 [1] []"#,
                "positive exposure at row 2",
            ),
            (
                r#"(d.with_column (str_column "k" ["a","b","a"])).label_sample 2 [1] []"#,
                "two response labels",
            ),
        ],
    );
}

#[test]
fn explicit_contrasts_receive_the_original_column_id_for_each_response_kind() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_responses::*
use std::stats::design::*
my d = delimited_frame "," [int_type,int_type,float_type,str_type,str_type] "y,n,h,name,g\n1,3,1,X,A\n2,4,2,Y,B\n0,2,3,Y,A"
my coding j k =
    if not (j == 4): builtin::abort "wrong category position"
    sum_contrasts k
my a = frame_count_contrasts coding 0 [] [4] d
my b = frame_exposure_contrasts coding 0 2 [] [4] d
my c = frame_trial_contrasts coding 0 1 [] [4] d
my labels = frame_label_contrasts coding 3 [] [4] d
a.rows
a.rows == b.rows
a.rows == c.rows
a.rows == labels.rows
labels.levels"#;
    assert_eq!(
        roots(source),
        [
            "[[1.0], [-1.0], [1.0]]",
            "true",
            "true",
            "true",
            r#"["X", "Y"]"#,
        ]
    );
}
