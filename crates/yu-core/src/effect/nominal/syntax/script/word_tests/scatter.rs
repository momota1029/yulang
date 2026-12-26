//! Restore the VM loop on the same checked image. Count completed
//! reductions separately so a fallback alone cannot satisfy the test.
use super::*;

const SOURCE: &str = r#"my ids = [1,0,1,1,0]
my values = [1.0e20,-0.0,1.0,-1.0e20,2.5]
my weights = [1.0,1.0,3.0,1.0,2.0]
my $bins = [(3,-0.0,0.0),(4,0.0,0.0)]
my old = $bins
for i in 0..<builtin::length ids:
    my k = ids[i]
    my (n,s,t) = $bins[k]
    &bins[k] = (n+2,s+values[i],t+weights[i]*values[i])
say ($bins,old)"#;

#[test]
fn repeated_indices_keep_aliases_seeds_and_rounding_order() {
    let ((out, _), hits) = Step::test_scatter_runs(|| compare_sums(SOURCE, 1));
    assert_eq!(hits, 1);
    assert_eq!(
        out,
        b"([(7, 2.5, 5.0), (10, 0.0, 0.0)], [(3, -0.0, 0.0), (4, 0.0, 0.0)])\n"
    );
}

#[test]
fn invalid_index_short_column_and_late_promotion_keep_original_behavior() {
    for source in [
        SOURCE.replace("[1,0,1,1,0]", "[1,0,-1,1,0]"),
        SOURCE.replace("[1,0,1,1,0]", "[1,0,2,1,0]"),
        SOURCE.replace("[1.0,1.0,3.0,1.0,2.0]", "[1.0,1.0]"),
    ] {
        let ((out, result), hits) = Step::test_scatter_runs(|| compare_reductions(&source, 1));
        assert_eq!(hits, 0);
        assert!(out.is_empty());
        assert!(result.unwrap_err().contains("out of bounds"));
    }
    let wide = SOURCE.replace("(4,0.0,0.0)", "(9223372036854775804,0.0,0.0)");
    let ((out, _), hits) = Step::test_scatter_runs(|| compare_sums(&wide, 1));
    assert_eq!(hits, 0);
    assert!(
        String::from_utf8(out)
            .unwrap()
            .contains("9223372036854775810")
    );
}

#[test]
fn changed_index_cross_field_reads_and_effects_are_not_independent() {
    for source in [
        SOURCE.replace("&bins[k]", "&bins[0]"),
        SOURCE.replace("s+values[i]", "s+t"),
        SOURCE.replace("&bins[k]", "say k\n    &bins[k]"),
    ] {
        compare_sums(&source, 0);
    }
}

#[test]
fn appended_columns_keep_separate_product_and_sum_rounding() {
    // The first product rounds up to 2^54. Contracting with the seed
    // would give -1.0. The untouched second bin retains the seed.
    let source = r#"my ids = [0,0,0,0]
my x = [134217729.0,0.0,0.0,0.0]
my y = [134217727.0,1.0,1.0,1.0]
my counts = [1,2,3,4]
my $out = (0..<2).map: \_ -> (-18014398509481984.0,0)
for i in 0..<builtin::length ids:
    my k = ids[i]
    my (t,n) = $out[k]
    &out[k] = (t+x[i]*y[i],n+counts[i])
say $out"#;
    let (((out, _), scatters), fills) =
        Step::test_fill_runs(|| Step::test_scatter_runs(|| compare_sums(source, 2)));
    assert_eq!((fills, scatters), (1, 1));
    assert_eq!(out, b"[(0.0, 10), (-18014398509481984.0, 0)]\n");
}

#[test]
fn product_and_difference_check_intermediates_before_adding() {
    let source = r#"my ids = [0,0,0,0]
my x = [2,7,0,0]
my y = [-1,2,0,0]
my $bins = [(0,0)]
for i in 0..<builtin::length ids:
    my k = ids[i]
    my (a,b) = $bins[k]
    &bins[k] = (a+x[i]*y[i],b+(x[i]-y[i]))
say $bins"#;
    let ((out, _), hits) = Step::test_scatter_runs(|| compare_sums(source, 1));
    assert_eq!(hits, 1);
    assert_eq!(out, b"[(12, 8)]\n");

    // The second product exceeds i64::MAX even though its sum fits.
    let wide = source.replace("[2,7,0,0]", "[2,4611686018427387904,0,0]");
    let ((out, _), hits) = Step::test_scatter_runs(|| compare_sums(&wide, 1));
    assert_eq!(hits, 0);
    assert_eq!(out, b"[(9223372036854775806, 4611686018427387905)]\n");

    // A later column can overflow after all additions to the first
    // column have succeeded. The VM must restart with both old seeds.
    let late = wide
        .replace("a+x[i]*y[i]", "a+x[i]")
        .replace("b+(x[i]-y[i])", "b+x[i]*y[i]");
    let ((out, _), hits) = Step::test_scatter_runs(|| compare_sums(&late, 1));
    assert_eq!(hits, 0);
    assert_eq!(out, b"[(4611686018427387906, 9223372036854775806)]\n");
}
