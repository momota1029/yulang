//! Count copies of list prefixes independently of timings and of the output fixture.
use std::sync::Arc;
use yu_core::effect::nominal::syntax::script::{RunInput, RunTarget};

fn check_storage(body: &str, expected: &str) {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(8 << 20)
            .spawn_scoped(scope, || {
                let source: Arc<str> = format!(
                    r#"use std::bioc::sparse::*
use std::bioc::matrix_market::*
my n = 256
my ids = (0..<n).map: \k -> k
my xs = ids.map: \k -> k+1.0
my zero = ids.map: \k -> 0
my m = sparse_matrix n 1 ids zero xs
{body}"#
                )
                .into();
                let input = RunInput::standard(&source, None, true, true).unwrap();
                input
                    .execute(|target| {
                        let RunTarget::Registers(program) = target else {
                            panic!("this test needs the register interpreter's list counters")
                        };
                        let (bytes, stats) = program.observe(65536).unwrap();
                        assert_eq!(bytes, expected.as_bytes());
                        // A single quadratic append of 256 elements copies 32,640.
                        // Allow linear materialization, including the log-sized
                        // stack of coordinate runs and appends during merges.
                        assert!(stats.copied_items < 8192, "{body}: {stats:?}");
                        Ok(Vec::new())
                    })
                    .unwrap();
            })
            .unwrap()
            .join()
            .unwrap_or_else(|e| std::panic::resume_unwind(e))
    });
}

#[test]
fn sparse_assembly_avoids_recopied_prefixes_across_both_shapes() {
    check_storage(
        r#"my rev = sparse_matrix n 1 (ids.map: \i -> n-1-i) zero xs
my empty = sparse_matrix 0 n [] [] []
my dense = sparsify (xs.map: \x -> [x])
my reduced = sparse_matrix n 1 (ids.map: \i -> builtin::int_div(i,2)) zero xs
say: (rev.values[0],rev.values[255],empty.col_ptr[256],dense.nnzero,reduced.nnzero)
my sub = m.sparse_subset ids [0]
my wide = m.sparse_transpose.sparse_subset [0] ids
my reps = m.sparse_subset (ids+ids) [0]
say: (sub.nnzero,wide.nnzero,reps.nnzero,reps.values[511])"#,
        "(256.0, 1.0, 0, 256, 128)\n(256, 256, 512, 256.0)\n",
    );
}

#[test]
fn sparse_joins_and_column_products_have_no_quadratic_list_prefix() {
    check_storage(
        r#"my joined = m.sparse_rbind m
my picked = m.sparse_take_cols [0,0]
my doubled = m.sparse_add m
my inner = m.sparse_transpose.sparse_product m
my scaled = m.sparse_product (sparse_matrix 1 1 [0] [0] [2.0])
say: (joined.row_index[511],picked.col_ptr[2],doubled.values[1],inner.values[0],scaled.values[255])"#,
        "(511, 512, 4.0, 5625216.0, 512.0)\n",
    );
}

#[test]
fn market_roundtrip_does_not_recopy_all_earlier_records() {
    check_storage(
        r#"my copy = parse_matrix_market (matrix_market m)
say: (copy.nnzero,copy.col_ptr[1],copy.values[0],copy.values[255])"#,
        "(256, 256, 1.0, 256.0)\n",
    );
}

#[test]
fn weighted_summaries_do_not_copy_every_earlier_observation() {
    check_storage(
        r#"my unit = ids.map: \_ -> 1.0
my diag = sparse_matrix n n ids ids xs
my med = m.col_weighted_medians unit
my mad = m.col_frequency_mads (ids.map: \_ -> 1)
my sparse = diag.col_weighted_medians xs
say: (med[0],mad[0] == 1.4826*64.0,sparse[255],(diag.col_collapse ids)[255])"#,
        "(128.5, true, 0.0, 256.0)\n",
    );
}

#[test]
fn indexed_quicksort_does_not_copy_a_growing_prefix_per_swap() {
    check_storage(
        r#"use std::bioc::missing::*
my unit = xs.map: \_ -> 1.0
my even = (0..<128).map: \k -> 2*k
my gaps = (sparse_matrix n 1 [] [] []).with_missing even (even.map: \_ -> 0)
my med = (m.col_weighted_medians_r unit)[0]
my mad = (m.col_weighted_mads_r unit)[0]
say: (med,mad == 1.4826*64.0,(gaps.col_observed_weighted_medians_r xs)[0])"#,
        "(128.5, true, 0.0)\n",
    );
}

#[test]
fn a_scan_on_a_single_long_axis_does_not_copy_every_completed_prefix() {
    check_storage(
        r#"use std::stats::series::*
my unit = ids.map: \_ -> 1.0
say: ((cumsum unit)[255],(cumprod unit)[255],(cummin xs)[255],(cummax xs)[255])
say: ((ewma 0.5 unit)[255],(rolling_sum 3 xs)[253],(rolling_mean 3 xs)[0])"#,
        "(256.0, 1.0, 1.0, 256.0)\n(1.0, 765.0, 2.0)\n",
    );
}

#[test]
fn sparse_differences_do_not_copy_the_column_prefix() {
    check_storage(
        r#"use std::bioc::series::*
my diag = sparse_matrix n n ids ids xs
my a = m.sparse_col_diffs 1
my b = diag.sparse_row_diffs 1
say: (a.nnzero,a.values[254],b.nnzero,b.values[509],(m.col_cumsums)[255])
say: (m.col_sd_diffs 1,m.col_tabulates [0.0,1.0,256.0],(diag.col_prods)[0])"#,
        "(255, 1.0, 510, 256.0, [32896.0])\n([0.0], [[0, 1, 1]], 0.0)\n",
    );
}

#[test]
fn numeric_measurements_and_presence_bits_are_filled_without_pair_prefixes() {
    check_storage(
        r#"use std::stats::table::*
my data = (0..<n).map: \i -> if i == 0: ["NA"] else: ["1"]
my t = [["x"]]+data
my col = numeric_column_at 0 t
say: (col.present[0],col.values[0],col.values[255])"#,
        "(false, 0.0, 1.0)\n",
    );
}

#[test]
fn merging_a_pattern_with_a_numeric_column_avoids_quadratic_copies() {
    check_storage(
        r#"use std::bioc::missing::*
my z = m.with_missing [0,100,200] [0,0,0]
my s = z.masked_subset [0,1,100,1] [0,0]
my a = z.masked_transpose
say: (z.col_observed_sums,z.col_observed_medians,s.col_missing_counts,a.row_missing_counts)
say: (z.col_observed_means[0] == 32593.0/253,z.col_observed_vars[0] > 5400.0)"#,
        "([32593.0], [129.0], [2, 2], [3])\n(true, true)\n",
    );
}

#[test]
fn wide_headers_and_large_or_many_groups_do_not_copy_every_earlier_key() {
    check_storage(
        r#"use std::stats::group::*
use std::stats::table::*
my keys = ids.map: \i -> "s%{i}"
my data = ids.map: \i -> "%{i}"
my col = numeric_column_at 255 [keys,data]
my same = group_indices (ids.map: \_ -> "same")
my mixed = factor (ids.map: \i -> if i == 255: "s0" else: keys[i])
my d = (group_by keys xs).summary
say: (col.values[0],same.indices[0][255],mixed.codes[255],builtin::length mixed.levels,d.max[255])"#,
        "(255.0, 255, 0, 255, 256.0)\n",
    );
}

#[test]
fn selecting_an_entire_fallback_column_does_not_copy_both_arrays_per_row() {
    check_storage(
        r#"use std::stats::dataframe::*
my none = ids.map: \_ -> false
my d = dataframe [masked_int_column "holes" zero none,int_column "ids" ids,bool_column "take" none]
my a = d.ints 0
my b = d.ints 1
my c = a.coalesce b
my e = (d.bools 2).if_else a b
my total = c.zip_present e: \x y -> x+y
say: (c.missing_count,e.missing_count,total.required[255],a.missing_count)"#,
        "(0, 0, 510, 256)\n",
    );
}

#[test]
fn interleaved_group_offsets_stay_on_registers_without_quadratic_prefix_appends() {
    check_storage(
        r#"use std::stats::dataframe::*
use std::stats::frame_groups::*
my parity = ids.map: \i -> builtin::int_mod(i,2)
my d = dataframe [int_column "k" parity,int_column "id" ids]
my g = d.grouped [0]
my previous = g.lag 3 d
my later = g.lead 2: d.ints 1
my changes = g.row_diff 1: d.ints 1
say: ((previous.ints 1).missing_count,(previous.ints 1).values[255],later.values[0],changes.observed[0])"#,
        "(6, 249, 4, 2)\n",
    );
}

#[test]
fn ungrouped_offsets_need_no_grouped_call_to_reach_the_register_interpreter() {
    check_storage(
        r#"use std::stats::dataframe::*
my d = dataframe [int_column "value" ids]
my earlier = d.lag 2
my later = (d.ints 0).lead 1
my flag = (d.ints 0).changed 3
say: ((earlier.ints 0).values[255],later.missing_count,flag.missing_count,flag.observed[0])"#,
        "(253, 1, 3, true)\n",
    );
}

#[test]
fn interleaved_runs_and_edges_assign_positions_without_rebuilding_prefixes() {
    check_storage(
        r#"use std::stats::dataframe::*
use std::stats::frame_groups::*
my parity = ids.map: \i -> builtin::int_mod(i,2)
my early = ids.map: \i -> i < 128
my d = dataframe [int_column "key" parity,bool_column "early" early,int_column "value" ids]
my g = d.grouped [0]
my r = g.runs [1]
my s = g.split_before: ids.map: \i -> i == 128 or i == 129
say: ((d.runs [1]).sizes,r.codes == s.codes,r.row_index.required[255],r.group_size.required[0])
say: (((r.first_rows 1).ints 2).required,((r.last_rows 1).ints 2).required)"#,
        "([128, 128], true, 63, 64)\n([0, 1, 128, 129], [126, 127, 254, 255])\n",
    );
}

#[test]
fn grouped_and_plain_scans_use_registers_without_copying_each_partial_result() {
    check_storage(
        r#"use std::stats::dataframe::*
use std::stats::frame_groups::*
my parity = ids.map: \i -> builtin::int_mod(i,2)
my d = dataframe [int_column "key" parity,int_column "value" ids,float_column "float" xs]
my g = d.grouped [0]
my values = d.ints 1
my total = g.running_sum values
my mean = g.running_mean: d.floats 2
my custom = g.scan_present values 10: \s v -> s+v
say: (total.required[255],mean.required[255],custom.required[255],values.running_sum.required[255])
say: (values.running_count.required[255],(g.running_min values).required[255],(g.running_max values).required[254])"#,
        "(16384, 129.0, 16394, 32640)\n(256, 1, 254)\n",
    );
}

#[test]
fn carrying_across_interleaved_gaps_preserves_the_input_and_avoids_prefix_copies() {
    check_storage(
        r#"use std::stats::dataframe::*
use std::stats::frame_groups::*
my parity = ids.map: \i -> builtin::int_mod(i,2)
my visible = ids.map: \i -> i < 2 or i > 253
my d = dataframe [int_column "k" parity,masked_int_column "x" ids visible,int_column "t" ids]
my g = d.grouped [0]
my x = d.ints 1
my before = g.carry_forward_limit 64 x
my after = g.carry_backward x
my t = g.interpolate_at (d.ints 2) x
say: (before.present[128],before.present[130],after.required[127],t.required[129])
say: ((g.gap_size x).required[129],(g.rows_since_present x).required[129],(g.rows_until_present x).required[129])
say: (x.gap_size.required[129],x.missing_count,t.missing_count)"#,
        "(true, false, 255, 129.0)\n(126, 64, 63)\n(252, 252, 0)\n",
    );
}

#[test]
fn quoted_fields_and_rows_do_not_copy_the_full_prefix_for_each_byte_or_cell() {
    check_storage(
        r#"use std::stats::table::*
my q = builtin::bytes_to_utf8_lossy [34]
my names = ids.map: \i -> q+"v%{i}"+q
my across = delimited ",": builtin::str_join names ","
my down = delimited ",": builtin::str_join names "\r\n"
my escaped = delimited ",": q.repeat 514
say: (across[0][255],down[255][0],escaped[0][0].len)"#,
        "(v255, v255, 256)\n",
    );
}

#[test]
fn file_reader_buffers_physical_lines_and_logical_rows_without_copying_every_prefix() {
    check_storage(
        r#"use std::bioc::files::*
my q = builtin::bytes_to_utf8_lossy [34]
my key = "港\n".repeat 256
my body = "id,x\n"+q+key+q+",0\n"+("v,1\n".repeat 254)+"w,9"
my total = (std::text::str::to_bytes body).len
my provide (x: [_] _) = catch x:
    std::io::file::file::read_chunk (p,start,size), k ->
        if total > size: builtin::abort "sample exceeds one chunk"
        if start == 0: provide: k (result::ok (body,total))
        else: provide: k (result::ok ("",start))
    v -> v
my path = std::text::path::of_bytes: std::text::str::to_bytes "readings.csv"
my input = csv_matrix(columns=just [1],path)
my read z i rows = z+[(i,builtin::length rows,rows[0][0],rows[255][0])]
my blocks = provide: input.fold_file_blocks 256 [] read
say blocks.state"#,
        "[(0, 256, 0.0, 9.0)]\n",
    );
}

#[test]
fn fixed_seed_draws_and_paired_samples_do_not_rebuild_earlier_values() {
    check_storage(
        r#"use std::stats::sample::*
use std::stats::resampling::*
my u = runif 42 n
my v = rnorm 42 n
my shuffled = sample_indices 42 n n
my replacement = resample 42 n xs
my diff a b = a[0]-b[0]
my pairs = bootstrap_pairs 42 1 diff xs xs
my blocks = block_indices 42 1 n false
say: (u.seed,v.seed,shuffled.seed,replacement.seed)
say: (shuffled.values[0],replacement.values[0],pairs.seed,pairs.values[0],blocks.values[0])"#,
        "(1169081659, 1808852459, 1169081659, 1169081659)\n(101, 102.0, 1169081659, 0.0, 101)\n",
    );
}

#[test]
fn permutation_groups_and_replicate_outputs_do_not_rebuild_both_prefixes() {
    check_storage(
        r#"use std::stats::*
use std::stats::sample::*
use std::stats::resampling::*
my one a b = a[0]-b[0]
my sample = (0..<63).map: \i -> 1.0*i
my p = exact_permutation 64 one [63.0] sample
my swaps = permutation_swaps 42 1 one xs xs
my reps = bootstrap 42 n mean [1.0,3.0,5.0]
my groups = stratified_bootstrap 42 n ["a","b","b"] mean [2.0,3.0,5.0]
say: (p.allocations,p.extreme,swaps.seed,swaps.extreme)
say: (reps.seed,groups.seed,builtin::length groups.values)"#,
        "(64, 2, 1169081659, 1)\n(1761125363, 1761125363, 256)\n",
    );
}

#[test]
fn column_parameters_and_parallel_pca_do_not_copy_each_feature_prefix() {
    check_storage(
        r#"use std::bioc::pcatools::*
use std::bioc::scaled::*
use std::bioc::delayed::*
my rows = xs.map: \x -> [x,0.0,-x]
my table = [xs,xs.map(\x -> 0.0),xs.map(\x -> -x)]
my scale = fit_column_scale(delayed_rows table)
my trial = parallel_pca(rank=just 1,42,2,rows)
say: (scale.centers[255],scale.scales[255],trial.seed,trial.n,trial.proportions[0])
say: (builtin::length trial.original.loadings,trial.original.variance[0],trial.original.kept[255])"#,
        "(0.0, 256.0, 443356148, 1, 0.0)\n(256, 100.0, 255)\n",
    );
}

#[test]
fn intervals_and_run_lengths_do_not_recopy_the_previous_segments() {
    check_storage(
        r#"use std::bioc::ranges::*
use std::bioc::vectors::*
my starts = ids.map: \i -> 2*i+1
my a = iranges starts (ids.map: \_ -> 1)
my cov = a.coverage
my merged = a.reduce_ranges
my split = a.disjoin_ranges
my h = a.find_overlaps a
my runs = rle ids
say: (cov.size,builtin::length cov.values,cov.sum_runs,cov.decode_runs[510])
say: (merged.starts[255],split.starts[255],h.subjects[255],runs.decode_runs[255])"#,
        "(511, 511, 256, 1)\n(511, 511, 255, 255)\n",
    );
}

#[test]
fn kd_splits_do_not_recopy_the_entire_reference_prefix() {
    check_storage(
        r#"use std::bioc::neighbors::*
my index = m.kd_index
my near = index.find_knn_at 2 [0,127,255]
say near.index
say: index.count_query_neighbors 1.0 [[128.0]]"#,
        "[[1, 2], [126, 128], [254, 253]]\n[3]\n",
    );
}

#[test]
fn paired_neighborhoods_do_not_recopy_the_edge_prefix() {
    check_storage(
        r#"use std::bioc::graphs::*
my pairs = ids.map: \i -> if builtin::int_mod i 2 == 0: [i+1] else: [i-1]
my g = pairs.snn_graph_by snn_number
say: (g.nnzero,g.sparse_value 255 254,g.sparse_value 0 255)"#,
        "(256, 2.0, 0.0)\n",
    );
}

#[test]
fn adjacent_numeric_and_logical_runs_do_not_recopy_the_retained_prefix() {
    check_storage(
        r#"use std::bioc::vectors::*
my flags = rle_logical (ids.map: \i -> builtin::int_mod(i,2) == 0)
my kept = (rle_numeric xs).keep_runs flags
say: (kept.size,kept.mean_runs,kept.take_run_values [127,0])"#,
        "(128, 128.0, [255.0, 1.0])\n",
    );
}

#[test]
fn weighted_covariance_builds_columns_and_products_once() {
    check_storage(
        r#"use std::stats::weights::*
use std::stats::covariance::*
my w = ids.map: \_ -> 1.0
my rows = xs.map: \x -> [x,2.0*x]
my tall = weighted_covariance_matrix w rows
my wide = weighted_covariance_matrix [1.0,1.0] [xs, xs.map(\x -> 2.0*x)]
say: (tall[0][0] == weighted_variance w xs,tall[0][1] == 2.0*tall[0][0],wide[0][255])"#,
        "(true, true, 128.0)\n",
    );
}

#[test]
fn masked_weighted_summaries_keep_the_original_positions_without_repeated_copies() {
    check_storage(
        r#"use std::bioc::missing::*
my even = (0..<128).map: \k -> 2*k
my cols = even.map: \_ -> 0
my w = xs.map: \_ -> 1.0
my x = m.with_missing even cols
my gaps = (sparse_matrix n 1 [] [] []).with_missing even cols
my spread = (x.col_observed_weighted_vars w)[0]
say: ((x.col_observed_weighted_means w)[0],(x.col_observed_weighted_medians w)[0])
say: ((gaps.col_observed_weighted_medians w)[0],spread > 0.0)"#,
        "(129.0, 129.0)\n(0.0, true)\n",
    );
}

#[test]
fn paired_columns_share_the_selection_without_copying_each_prefix() {
    check_storage(
        r#"use std::stats::*
my ys = xs.map: \x -> -x
my pos = xs.map: \_ -> true
my even = ids.map: \i -> builtin::int_mod(i,2) == 0
my w = ids.map: \i -> 1.0
my sparse = even.map: \z -> if z: 0.0 else: 1.0
my full = complete_pairs pos pos xs ys
my sub = complete_pairs pos even xs ys
say: (builtin::length full.x,full.x[255],full.y[0])
say: (builtin::length sub.x,sub.x[127],sub.y[1])
say: weighted_pvariance w xs > 5461.0
say: weighted_pvariance sparse xs"#,
        "(256, 256.0, -1.0)\n(128, 255.0, -3.0)\ntrue\n5461.0\n",
    );
}
