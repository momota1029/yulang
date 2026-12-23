//! Native checks of the public file readers across real chunk boundaries.
use super::{Prelude, RunError, native::run_files};
use yu_core::effect::nominal::syntax::script::Script;

const MARKET: &str = r#"use std::bioc::sparse::*
use std::bioc::matrix_market::*
my names = args::get()
my p = std::text::path::of_bytes: std::text::str::to_bytes names[0]
"#;

fn with_file(source: String, test: fn(&Script)) {
    std::thread::Builder::new()
        .stack_size(8 << 20)
        .spawn(move || {
            let image = Prelude::standard()
                .unwrap()
                .compile_script(source.into())
                .unwrap();
            test(&image)
        })
        .unwrap()
        .join()
        .unwrap_or_else(|e| std::panic::resume_unwind(e));
}

#[test]
fn fold_mtx_delivers_record_order_before_cancellation_even_across_chunk_boundaries() {
    let src = r#"my push a (e: sparse_entry) = a+[(e.row,e.col,e.value)]
my stream = fold_mtx p [] push
my full = fold_matrix_market (std::io::file::read_text p) [] push
say: (stream.rows,stream.cols,stream.records,stream.state)
say: (full.rows,full.cols,full.records,full.state)
say: (read_mtx p).nnzero"#;
    with_file(format!("{MARKET}{src}"), |image| {
        let head = "%%MatrixMarket matrix coordinate real skew-symmetric\r\n%";
        let tail = "\r\n3 3 3\r\n3 1 1.25e+1\r\n2 1 0\n\n% gap\n3 1 -12.5";
        // Split a CRLF pair, a number and a long multi-byte comment.
        for extra in [1, 15, -65_545] {
            let padding = (65_536 - head.len()).checked_add_signed(-extra).unwrap();
            let comment = "山".repeat(padding / 3) + &" ".repeat(padding % 3);
            let text = format!("{head}{comment}{tail}");
            let got = run_files(image, &[text.as_bytes()]).unwrap();
            let row = "(3, 3, 3, [(2, 0, 12.5), (0, 2, -12.5), (1, 0, 0.0), (0, 1, -0.0), (2, 0, -12.5), (0, 2, 12.5)])";
            assert_eq!(got, format!("{row}\n{row}\n0\n"));
        }
    });
}

#[test]
fn fold_mtx_can_finish_without_decoding_a_later_invalid_sequence() {
    let src = r#"act stop:
    our done: float -> never
my first state (e: sparse_entry) = stop::done e.value
my sample = catch fold_mtx p 0.0 first:
    stop::done v, _ -> v
    result -> result.state
say sample
my result = catch (read_mtx p).rows:
    std::io::file::io_err::failed (path,msg), _ -> -1
    n -> n
say result"#;
    with_file(format!("{MARKET}{src}"), |image| {
        let bytes = b"%%MatrixMarket matrix coordinate integer general\n2 2 2\n1 1 3\n2 1 \xff\n";
        assert_eq!(run_files(image, &[bytes]).unwrap(), "3.0\n-1\n");
    });
}

#[test]
fn read_mtx_counts_physical_lines_and_checks_metadata_without_allocating_from_the_count() {
    with_file(format!("{MARKET}say: (read_mtx p).nnzero"), |image| {
        let prefix = "%%MatrixMarket matrix coordinate pattern general\n% first\n\n";
        for (tail, msg) in [
            ("2 3 1\n% gap\n\n3 1", "out of range on line 7"),
            ("2 3 1\n1 1 3", "invalid Matrix Market record on line 5"),
            ("2 3 1\n1 1\n2 1", "count mismatch"),
            ("2 3 9007199254740993\n1 1\n", "count mismatch"),
            ("% gap", "missing Matrix Market dimensions"),
        ] {
            let err = run_files(image, &[format!("{prefix}{tail}").as_bytes()]);
            assert!(
                matches!(&err, Err(RunError::Abort(m)) if m.contains(msg)),
                "{tail}: {err:?}"
            );
        }
    });
}

#[test]
fn fold_mtx_resumes_with_the_state_before_the_choice() {
    let src = r#"act choice:
    our weight: () -> int
my visit n (e: sparse_entry) =
    if e.row == 1: n+choice::weight()
    else: n+e.row+1
my both (x: [_] _) = catch x:
    choice::weight(), k -> both (k 1) + both (k 2)
    n -> [n]
say: both: (fold_mtx p 0 visit).state"#;
    with_file(format!("{MARKET}{src}"), |image| {
        let header = "%%MatrixMarket matrix coordinate real general\n3 3 3\n1 1 2\n2 1 3\n%";
        let input = format!("{header}{}\n3 1 4", "a".repeat(131077));
        assert_eq!(run_files(image, &[input.as_bytes()]).unwrap(), "[5, 6]\n");
    });
}

#[test]
fn an_empty_coordinate_file_never_calls_the_step() {
    let body = r#"my skip x e = if e.row == 0: builtin::abort "unexpected" else: builtin::abort "entry"
my r = fold_mtx p 7 skip
say: (r.rows,r.cols,r.records,r.state)"#;
    with_file(format!("{MARKET}{body}"), |image| {
        let text = "%%MatrixMarket matrix coordinate real general\n0 3 0\n% no coordinates\n";
        assert_eq!(
            run_files(image, &[text.as_bytes()]).unwrap(),
            "(0, 3, 0, 7)\n"
        );
    });
}

#[test]
fn constructor_accumulators_cross_chunk_boundaries_and_survive_an_empty_file_body() {
    let body = r#"my file = csv_matrix(columns=just [1],path 0)
my top state i row = case state:
    nil -> just (i,row[0])
    just (at,x) -> if x < row[0]: just (i,row[0]) else: state
my r = file.fold_file_rows nil top
my blocks = file.fold_file_blocks 2 nil: \state i rows -> just (i,builtin::length rows)
say r.state
say blocks.state"#;
    with_file(format!("{FILES}{body}"), |image| {
        let data = format!("id,n\nfirst,3\n{},7\nend,4", "名".repeat(25_000));
        assert_eq!(
            run_files(image, &[data.as_bytes()]).unwrap(),
            "just (1, 7.0)\njust (2, 1)\n"
        );
        assert_eq!(run_files(image, &[b"id,n\n"]).unwrap(), "nil\nnil\n");
    });
}

#[test]
fn constructor_state_agrees_for_memory_and_streamed_coordinates() {
    let body = r#"my step s (e:sparse_entry) = case s:
    nil -> just e.value
    just x -> just (x+e.value)
my r = fold_mtx p nil step
my m = fold_matrix_market (std::io::file::read_text p) nil step
say: (r.state,m.state)"#;
    with_file(format!("{MARKET}{body}"), |image| {
        for (data, expected) in [
            ("0 3 0\n", "(nil, nil)\n"),
            ("2 3 2\n1 1 3\n2 2 -1", "(just 2.0, just 2.0)\n"),
        ] {
            let text = format!("%%MatrixMarket matrix coordinate real general\n{data}");
            assert_eq!(run_files(image, &[text.as_bytes()]).unwrap(), expected);
        }
    });
}

const FILES: &str = r#"use std::bioc::files::*
my names = args::get()
my path i = std::text::path::of_bytes: std::text::str::to_bytes names[i]
"#;

#[test]
fn masked_feature_blocks_preserve_ids_and_present_zeros_after_projection() {
    let src = r#"use std::bioc::masked_files::*
use std::bioc::missing::*
use std::stats::missing::*
my f = csv_matrix(columns=just [3,1],path 0)
my table = f.read_masked_features 0
say: (table.col_ids,table.matrix.row_nobs,table.matrix.row_mean_estimates.present)
my saved = f.fold_masked_rows []: \a i row -> a+[row]
say: saved.state.map observed
my step a i ids m = a+[(i,ids,m.row_nobs,m.row_mean_estimates.present)]
my groups = fold_masked_feature_blocks 0 2 [] step f
say: groups.state
my single = f.fold_masked_blocks 9007199254740993 []: \a i m -> a+[(i,m.col_nobs)]
say: single.state
my flat = f.fold_masked_feature_rows 0 []: \a i id r -> a+[(i,id,observed r)]
say: flat.state
my anonymous = f.read_masked_matrix
say: anonymous.row_ids
print_masked_csv(block_size=2,table.row_ids,table.col_ids,table.matrix)"#;
    with_file(format!("{FILES}{src}"), |image| {
        let long = "緑".repeat(23_000);
        let data = format!("\u{feff}id,x,skip,y\r\nA,0,bad,4\r\n\"{long}\nB\",,a,0\nC,NA,x,");
        let got = run_files(image, &[data.as_bytes()]).unwrap();
        let want = format!(
            "([y, x], [2, 1, 0], [true, true, false])\n[[4.0, 0.0], [0.0], []]\n\
             [(0, [A, {long}\nB], [2, 1], [true, true]), (2, [C], [0], [false])]\n\
             [(0, [2, 1])]\n[(0, A, [4.0, 0.0]), (1, {long}\nB, [0.0]), (2, C, [])]\n\
             [0, 1, 2]\n,\"y\",\"x\"\n\"A\",4.0,0.0\n\"{long}\nB\",0.0,\n\"C\",,\n"
        );
        assert_eq!(got.len(), want.len());
        assert!(
            got == want,
            "masked records differ across the file chunk cut"
        );
    });
}

#[test]
fn masked_header_only_files_keep_their_width_and_invalid_cells_still_abort() {
    let src = r#"use std::bioc::masked_files::*
use std::bioc::missing::*
my file = tsv_matrix(path 0)
my table = file.read_masked_features 0
say: (table.col_ids,table.matrix.col_nobs)
my r = file.fold_masked_feature_blocks 0 3 0: \n i ids m -> n+1
say: (r.rows,r.cols,r.state)
print_masked_tsv(table.row_ids,table.col_ids,table.matrix)"#;
    with_file(format!("{FILES}{src}"), |image| {
        assert_eq!(
            run_files(image, &[b"id\tx\ty\n"]).unwrap(),
            "([x, y], [0, 0])\n(0, 2, 0)\n\t\"x\"\t\"y\"\n"
        );
        for (data, reason) in [
            ("id\tx\na\tNA\na\t2", "duplicate identifier"),
            ("id\tx\n\t1", "empty identifier"),
            ("id\tx\na\tNA\nb\tNaN", "invalid number in x at row 2"),
            ("id\tx\na\t1\nb", "ragged matrix"),
            ("id\tx\na\tNA\nb\t\"1", "unterminated quoted field"),
        ] {
            let got = run_files(image, &[data.as_bytes()]);
            assert!(
                matches!(&got, Err(RunError::Abort(m)) if m.contains(reason)),
                "{data:?}: {got:?}"
            );
        }
    });
}

#[test]
fn csv_blocks_skip_labels_and_preserve_logical_row_numbers_across_quoted_newlines() {
    let body = r#"my file = csv_matrix(columns=just [2,1],path 0)
my r = file.fold_file_rows []: \a i row -> a+[(i,row[0],row[1])]
say: (r.rows,r.cols,r.names,r.state)
my blocks = file.fold_file_blocks 2 []: \a i rows -> a+[(i,builtin::length rows,rows[0][1])]
say blocks.state
my total = fold_file_rows 0.0 (\a i row -> a+row[0]) file
say total.state"#;
    with_file(format!("{FILES}{body}"), |image| {
        let rows = format!(
            "\u{feff}station,\"v\",\"w\",unused\r\n\"blue, north\",1,-2,abc\r\n\"{}\r\n and \"\"south\"\"\",3,2,def\n\nc,4,1.2e2,ghi",
            "緑".repeat(25_000)
        );
        let got = run_files(image, &[rows.as_bytes()]).unwrap();
        assert_eq!(
            got,
            "(3, 2, [w, v], [(0, -2.0, 1.0), (1, 2.0, 3.0), (2, 120.0, 4.0)])\n[(0, 2, 1.0), (2, 1, 4.0)]\n120.0\n"
        );
    });
}

#[test]
fn tsv_reports_original_positions_with_no_header_and_keeps_zero_observations() {
    let body = r#"my a = tsv_matrix(header=false,columns=just [1,0],path 0)
my b = tsv_matrix(path 1)
my collect z i rows = z+[(i,builtin::length rows,rows[0][1])]
my obs = fold_file_blocks 2 [] collect a
my empty = fold_file_blocks 2 [] collect b
say: (obs.names, obs.state)
say: (empty.rows,empty.names,empty.state)"#;
    with_file(format!("{FILES}{body}"), |image| {
        let x = b"2.0\t-4\tID\n1.0\t0\tG\n7\t0.5\tX\n8\t0.0\tA\n";
        let y = b"u\tv\n";
        assert_eq!(
            run_files(image, &[x, y]).unwrap(),
            "([1, 0], [(0, 2, 2.0), (2, 2, 7.0)])\n(0, [u, v], [])\n"
        );
    });
}

#[test]
fn file_rows_validate_width_and_numbers_without_treating_bad_tokens_as_zero() {
    let body = r#"my file = csv_matrix(columns=just [1],path 0)
say: (file.fold_file_rows 0.0 (\a i row -> a+row[0])).state"#;
    with_file(format!("{FILES}{body}"), |image| {
        for (input, msg) in [
            ("", "empty matrix file"),
            ("id,id\n1,2", "duplicate column name"),
            ("x\n1", "column index out of bounds"),
            ("id,x\na,2\nb", "ragged matrix at data row 2"),
            ("id,x\na,2\nb,", "invalid number in x at row 2"),
            ("id,x\na,NaN", "invalid number in x at row 1"),
            ("id,x\n\"a,2", "unterminated quoted field"),
        ] {
            let err = run_files(image, &[input.as_bytes()]);
            assert!(
                matches!(&err, Err(RunError::Abort(m)) if m.contains(msg)),
                "{input:?}: {err:?}"
            );
        }
    });
}

fn check_numbers(out: &str, want: &[f64]) {
    let got = out
        .lines()
        .map(|line| line.parse::<f64>().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(got.len(), want.len(), "{out}");
    for (x, y) in got.iter().zip(want) {
        assert!((x - y).abs() < 2e-11 * y.abs().max(1.0), "{x} != {y}");
    }
}

#[test]
fn file_pca_labels_components_and_matches_held_out_columns_across_formats() {
    let body = r#"use std::bioc::file_pca::*
use std::bioc::sparse::*
my train = csv_matrix(columns=just [1,2],path 0)
my new = tsv_matrix(path 1)
my p = fit_file_pca(rank=just 1,block_size=2,train)
my take z i scores = z+[(i,builtin::length scores,scores[0][0])]
my r = p.fold_score_blocks 2 [] take new
say: (p.rows,p.names,r.rows,r.cols,r.names)
say: r.state.map: \(i,n,v) -> (i,n)
for (i,n,v) in r.state: say v
my rows = p.predict_rows: sparsify [[2.0,5.0],[3.0,-1.0]]
say rows[0][0]
say rows[1][0]
say p.variance[0]
say p.sdev[0]
for x in train.file_singular_values: say x"#;
    with_file(format!("{FILES}{body}"), |image| {
        let train = b",u,v\na,-1,0\nb,1,0\nc,0,-2\nd,0,2\n";
        let new = b"\tv\tlabel\tu\na\t5\tA\t2\nb\t3\tB\t1\nc\t-1\tC\t3\n";
        let out = run_files(image, &[train, new]).unwrap();
        let numbers = out
            .strip_prefix("(4, [u, v], 3, 1, [PC1])\n[(0, 2), (2, 1)]\n")
            .unwrap();
        check_numbers(
            numbers,
            &[
                5.0,
                -1.0,
                5.0,
                -1.0,
                80.0,
                (8.0_f64 / 3.0).sqrt(),
                8.0_f64.sqrt(),
                2.0_f64.sqrt(),
            ],
        );
        let missing = run_files(image, &[train, b"v\tw\n1\t2"]);
        assert!(matches!(missing, Err(RunError::Abort(m)) if m.contains("unknown identifier")));
    });
}

#[test]
fn file_pca_scaled_fit_keeps_extreme_magnitudes_in_range() {
    let body = r#"use std::bioc::file_pca::*
my f = csv_matrix(path 0)
my p = fit_file_pca(scale=true,block_size=1,f)
say p.sdev[0]
say p.variance[0]
my s = fold_score_blocks 3 [] (\a i block -> a+block) f p
for row in s.state: say row[0]
say: (file_singular_values(center=true,scale=true,f))[0]"#;
    with_file(format!("{FILES}{body}"), |image| {
        for magnitude in ["1.4e308", "1.4e-300", "1.4"] {
            let input = format!("x\n{magnitude}\n-{magnitude}\n-{magnitude}\n-{magnitude}");
            let out = run_files(image, &[input.as_bytes()]).unwrap();
            check_numbers(&out, &[1.0, 100.0, 1.5, -0.5, -0.5, -0.5, 3.0_f64.sqrt()]);
        }
    });
}

#[test]
fn wide_file_pca_recovers_loadings_and_projects_reordered_columns() {
    let body = r#"use std::bioc::file_pca::*
my f = csv_matrix(path 0)
my p = fit_file_pca(rank=just 1,block_size=4,f)
my z = p.fold_score_blocks 2 [] (\a i rows -> a+rows) (csv_matrix(path 1))
say p.sdev[0]
say p.variance[0]
say p.rotation[0][0]
say p.rotation[16][0]
say z.state[0][0]
for d in file_singular_values(center=true,block_size=1,f): say d"#;
    with_file(format!("{FILES}{body}"), |image| {
        // Each centered observation is a multiple of (1, 2, ..., 17).
        // Keep the two-unit steps visible at the large common origin.
        let table = |steps: &[i64], reverse: bool| {
            let mut ids = (1..=17).collect::<Vec<i64>>();
            if reverse {
                ids.reverse();
            }
            let mut lines = vec![
                ids.iter()
                    .map(|j| format!("x{j}"))
                    .collect::<Vec<_>>()
                    .join(","),
            ];
            for step in steps {
                let row = ids
                    .iter()
                    .map(|j| (10_000_000_000_000_000 + 2 * step * j).to_string());
                lines.push(row.collect::<Vec<_>>().join(","));
            }
            lines.join("\n")
        };
        let train = table(&[-1, 0, 1], false);
        let held = table(&[2], true);
        let out = run_files(image, &[train.as_bytes(), held.as_bytes()]).unwrap();
        let norm = 1785.0_f64.sqrt();
        check_numbers(
            &out,
            &[
                2.0 * norm,
                100.0,
                1.0 / norm,
                17.0 / norm,
                4.0 * norm,
                2.0 * norm * 2.0_f64.sqrt(),
                0.0,
                0.0,
            ],
        );
    });
}

#[test]
fn wide_file_scale_handles_extreme_units_before_the_transpose() {
    let body = r#"use std::bioc::file_pca::*
my f = csv_matrix(path 0)
my p = fit_file_pca(scale=true,rank=just 1,block_size=2,f)
say p.sdev[0]
say p.variance[0]
my z = p.fold_score_blocks 3 [] (\a i rows -> a+rows) f
for row in z.state: say row[0]
say: (file_singular_values(center=true,scale=true,f))[0]"#;
    with_file(format!("{FILES}{body}"), |image| {
        for unit in ["1.4e308", "1.4e-300"] {
            let high = [unit; 9].join(",");
            let low = vec![format!("-{unit}"); 9].join(",");
            let data = format!("a,b,c,d,e,f,g,h,i\n{high}\n{low}\n{low}\n{low}");
            let out = run_files(image, &[data.as_bytes()]).unwrap();
            check_numbers(&out, &[3.0, 100.0, 4.5, -1.5, -1.5, -1.5, 27.0_f64.sqrt()]);
        }
    });
}

#[test]
fn wide_file_keeps_the_smallest_nonzero_axis_and_its_loading() {
    let body = r#"use std::bioc::file_pca::*
my f = csv_matrix(path 0)
my p = fit_file_pca(center=false,block_size=2,f)
my scores = p.fold_score_blocks 2 [] (\a i rows -> a+rows) f
say: (file_singular_values(block_size=2,f))[1]
say p.sdev[1]
say scores.state[0][1]
say p.rotation[4][1]"#;
    with_file(format!("{FILES}{body}"), |image| {
        // Orthogonal rows, with the tiny direction in the last partial block.
        // Its square rounds to zero. An absolute tolerance would miss a lost axis.
        let input = b"a,b,c,d,e\n0,0,0,0,5e-324\n0,1,0,0,0";
        let out = run_files(image, &[input]).unwrap();
        let got = out
            .lines()
            .map(|line| line.parse::<f64>().unwrap())
            .collect::<Vec<_>>();
        let tiny = f64::from_bits(1);
        assert_eq!(got, [tiny, tiny, tiny, 1.0]);
    });
}

#[test]
fn wide_file_spectrum_allows_a_single_row_and_no_variation() {
    let body = r#"use std::bioc::file_pca::*
my f = csv_matrix(path 0)
say: (file_singular_values(block_size=1000,f))[0]
say: (file_singular_values(center=true,f))[0]"#;
    with_file(format!("{FILES}{body}"), |image| {
        let out = run_files(image, &[b"a,b,c\n3,4,0"]).unwrap();
        check_numbers(&out, &[5.0, 0.0]);
    });
}

#[test]
fn file_decompositions_validate_shapes_and_distinguish_zero_rank_from_no_variation() {
    let body = r#"use std::bioc::file_pca::*
my f = csv_matrix(path 0)
say: (file_singular_values(center=true,f))[0]
say f.fit_file_pca.sdev"#;
    with_file(format!("{FILES}{body}"), |image| {
        for (input, msg) in [
            ("x,y\n", "empty decomposition input"),
            ("x\n1", "at least two samples"),
            ("x\n3\n3\n3", "no variation"),
            ("x,y,z\n1,2,3\n1,2,3", "no variation"),
            (",v\na,2\nb,3", "empty column name"),
        ] {
            let err = run_files(image, &[input.as_bytes()]);
            assert!(
                matches!(&err, Err(RunError::Abort(m)) if m.contains(msg)),
                "{input:?}: {err:?}"
            );
        }
    });
    let body = r#"use std::bioc::file_pca::*
my f = csv_matrix(path 0)
say: (fit_file_pca(rank=just 2,scale=true,f)).sdev"#;
    with_file(format!("{FILES}{body}"), |image| {
        for (input, msg) in [
            ("x\n1\n2", "invalid decomposition rank"),
            ("x,y\n1,2\n3,2", "cannot scale a constant"),
            ("x,y,z\n1,2,3\n3,2,5", "cannot scale a constant"),
        ] {
            let err = run_files(image, &[input.as_bytes()]);
            assert!(
                matches!(&err, Err(RunError::Abort(m)) if m.contains(msg)),
                "{input:?}: {err:?}"
            );
        }
    });
}

const FEATURES: &str = "use std::bioc::pcatools::*\nuse std::bioc::pcatools_file::*\n";

#[test]
fn feature_files_align_annotations_before_filtering_and_project_by_retained_ids() {
    let body = r#"my train = csv_matrix(path 0)
my test = tsv_matrix(columns=just [3,1],path 1)
my header = test.fold_feature_rows 2 []: \a i id row -> a+[(id,row[0])]
say header.state
my data = [["sensor","unit"],["gain","u"],["offset","u"],["balance","v"],["constant","m"],["mirror","v"]]
my meta = [["site","value"],["c","3"],["a","1"],["d","4"],["b","2"]]
my fit = annotated_feature_pca(remove_var=just 0.2,block_size=2,rank=just 2,data,meta,train)
say: (fit.xvars,fit.yvars,fit.kept)
say fit.feature_data
say fit.metadata
my pred = project_feature_file(id_column=2,test,fit)
say: (pred.yvars,pred.components)
for v in fit.variance: say v
for row in pred.rotated:
    for x in row: say x"#;
    with_file(format!("{FILES}{FEATURES}{body}"), |image| {
        let train = b"sensor,a,b,c,d\nconstant,42,42,42,42\noffset,9,11,10,10\ngain,0,0,-2,2\nmirror,-2,-2,2,2\nbalance,-5,5,0,0\n";
        let new = b"ref\tstation_2\tid\tstation_1\nA\t0\tmirror\t2\nB\t1\tbalance\t0\nC\t4\tother\t2\nD\t-2\tgain\t1\nE\t10\toffset\t12\n";
        let out = run_files(image, &[train, new]).unwrap();
        let numbers = out
            .strip_prefix(concat!(
                "[(mirror, 2.0), (balance, 0.0), (other, 2.0), (gain, 1.0), (offset, 12.0)]\n",
                "([balance, mirror, gain, offset], [a, b, c, d], [4, 3, 2, 1])\n",
                "[[sensor, unit], [balance, v], [mirror, v], [gain, u], [offset, u]]\n",
                "[[site, value], [a, 1], [b, 2], [c, 3], [d, 4]]\n",
                "([station_1, station_2], [PC1, PC2])\n",
            ))
            .unwrap();
        let norm = 26.0_f64.sqrt();
        check_numbers(
            numbers,
            &[
                5200.0 / 76.0,
                1600.0 / 76.0,
                2.0 / norm,
                2.0,
                5.0 / norm,
                0.0,
            ],
        );
    });
}

#[test]
fn feature_file_projection_needs_distinct_keys_and_only_retained_features() {
    let body = r#"my m = csv_matrix(path 0)
my fit = pca_feature_file(remove_var=just 0.5,scale=true,m)
my result = fit.project_feature_file: csv_matrix(path 1)
say: (fit.xvars,result.yvars)
say result.rotated[0][0]"#;
    with_file(format!("{FILES}{FEATURES}{body}"), |image| {
        let train = "id,a,b,c\nflat,2,2,2\nlevel,1,2,3";
        let new = "id,z\nlevel,6";
        let out = run_files(image, &[train.as_bytes(), new.as_bytes()]).unwrap();
        check_numbers(out.strip_prefix("([level], [z])\n").unwrap(), &[4.0]);
        for (x, y, msg) in [
            ("id,a,b", new, "no features"),
            ("id,a,b\n,1,2", new, "empty identifier"),
            ("id,a,b\nx,1,2\nx,3,4", new, "duplicate identifier"),
            (train, "id,z\nmissing,2", "unknown identifier"),
            (train, "id,z\nlevel,6\nlevel,3", "duplicate identifier"),
        ] {
            let err = run_files(image, &[x.as_bytes(), y.as_bytes()]);
            assert!(
                matches!(&err, Err(RunError::Abort(m)) if m.contains(msg)),
                "{x:?} {y:?}: {err:?}"
            );
        }
    });
}

#[test]
fn feature_id_is_never_silently_used_as_an_observation() {
    let body = r#"my f = csv_matrix(columns=just [1,0],path 0)
say: (fold_feature_rows 1 0 (\z i key row -> z+1) f).state"#;
    with_file(format!("{FILES}{body}"), |image| {
        for (input, msg) in [
            ("x\n1\n2", "feature column out of bounds"),
            ("u,v\n1,2\n3,4", "feature ID selected as a sample"),
        ] {
            let err = run_files(image, &[input.as_bytes()]);
            assert!(
                matches!(&err, Err(RunError::Abort(m)) if m.contains(msg)),
                "{input:?}: {err:?}"
            );
        }
    });
}

#[test]
fn sampled_features_share_filter_order_denominator_and_prediction_with_the_exact_model() {
    // Three sampled directions span all centered columns in four samples.
    let body = r#"my train = csv_matrix(path 0)
my data = [["sensor","unit"],["gain","u"],["offset","u"],["balance","v"],["constant","m"],["mirror","v"]]
my meta = [["site","value"],["c","3"],["a","1"],["d","4"],["b","2"]]
my p = annotated_random_feature_pca(remove_var=just 0.2,iterations=1,oversample=1,seed=42,2,data,meta,train)
my q = train.random_feature_pca 2
say: (p.kept,p.xvars,p.yvars)
say: (p.top_loadings 0 2).names
for x in p.variance: say x
for x in q.variance: say x
my scores = p.project_feature_file train
say p.rotated[0][0]
say scores.rotated[0][0]
say scores.rotated[0][1]"#;
    with_file(format!("{FILES}{FEATURES}{body}"), |image| {
        let train = b"sensor,a,b,c,d\nconstant,42,42,42,42\noffset,9,11,10,10\ngain,0,0,-2,2\nmirror,-2,-2,2,2\nbalance,-5,5,0,0\n";
        let out = run_files(image, &[train]).unwrap();
        let numbers = out
            .strip_prefix("([4, 3, 2, 1], [balance, mirror, gain, offset], [a, b, c, d])\n[balance, offset]\n")
            .unwrap();
        let a = 5200.0 / 76.0;
        let b = 1600.0 / 76.0;
        let score = -26.0_f64.sqrt();
        check_numbers(numbers, &[a, b, a, b, score, score, -2.0]);
    });
}

#[test]
fn feature_file_settings_fail_before_reading_an_invalid_input() {
    let body = r#"my m = csv_matrix(path 0)
my n = builtin::length names
my k = if n == 1: 0 else: 1
my seed = if n == 2: 0 else: 1
my fraction = if n == 3: 1.1 else: 0.0
my fit = random_feature_pca(seed=seed,remove_var=just fraction,k,m)
say fit.variance"#;
    with_file(format!("{FILES}{FEATURES}{body}"), |image| {
        for (n, msg) in [
            (1, "invalid decomposition rank"),
            (2, "seed outside"),
            (3, "probability outside"),
        ] {
            let err = run_files(image, &vec![&b""[..]; n]);
            assert!(
                matches!(&err, Err(RunError::Abort(m)) if m.contains(msg)),
                "{n}: {err:?}"
            );
        }
    });
}

#[test]
fn split_feature_rows_drop_padding_before_both_scaling_and_sample_projection() {
    let body = r#"my f = csv_matrix(path 0)
my p = pca_feature_file(rank=just 2,block_size=3,f)
say p.origins[0]+p.offsets[0]
say p.origins[1]+p.offsets[1]
for v in p.variance: say v
for x in p.sdev: say x
say: builtin::length p.rotated
say p.rotated[5][0]
say p.rotated[6][0]
say p.rotated[0][1]
my t = pca_feature_file(scale=true,block_size=3,f)
for x in t.sdev: say x"#;
    with_file(format!("{FILES}{FEATURES}{body}"), |image| {
        // Blocks of three cover seven samples. Treating the final two
        // padding values as observations would change both large centers.
        let x = b"channel,a,b,c,d,e,f,g\nu,9,11,10,10,10,10,10\nv,20,20,20,20,20,17,23\n";
        let got = run_files(image, &[x]).unwrap();
        let root = 3.0_f64.sqrt();
        check_numbers(
            &got,
            &[
                10.0,
                20.0,
                90.0,
                10.0,
                root,
                1.0 / root,
                7.0,
                -3.0,
                3.0,
                -1.0,
                1.0,
                1.0,
            ],
        );
    });
}

#[test]
fn market_runs_and_output_spans_can_cross_a_long_column_and_empty_columns() {
    let source = r#"my m = read_mtx p
print_mtx(block_size=128,m)"#;
    with_file(format!("{MARKET}{source}"), |image| {
        use std::fmt::Write;
        let header = "%%MatrixMarket matrix coordinate real general\n";
        let mut input = format!("{header}%{}\n1031 7 1034\n", "界".repeat(21_846));
        let mut expected = format!("{header}1031 7 1032\n");
        for i in 1..=1031 {
            writeln!(input, "{i} 2 {i}").unwrap();
            writeln!(expected, "{i} 2 {i}.0").unwrap();
        }
        // The last three records straddle runs of unequal length.
        input.push_str("1 6 1e20\n1 6 3\n1 6 -1e20");
        expected.push_str("1 6 3.0\n");
        let output = run_files(image, &[input.as_bytes()]).unwrap();
        assert_eq!(output, expected);
    });
}

#[test]
fn selected_market_input_uses_only_requested_axes_even_above_binary64_integer_precision() {
    let source = r#"my n = 9007199254741111
my m = read_mtx_subset [n-1,0,n-1] [n-2,0,n-2] p
say m.realize"#;
    with_file(format!("{MARKET}{source}"), |image| {
        let text = concat!(
            "%%MatrixMarket matrix coordinate real general\n",
            "9007199254741111 9007199254741111 6\n",
            "9007199254741111 9007199254741110 1e20\n",
            "2 2 1e308\n1 1 42\n2 2 1e308\n",
            "9007199254741111 9007199254741110 -5\n",
            "9007199254741111 9007199254741110 -1e20\n",
        );
        assert_eq!(
            run_files(image, &[text.as_bytes()]).unwrap(),
            "[[-5.0, 0.0, -5.0], [0.0, 42.0, 0.0], [-5.0, 0.0, -5.0]]\n"
        );
    });
}

#[test]
fn selection_validates_dimensions_counts_and_records_even_outside_the_requested_cells() {
    with_file(
        format!("{MARKET}say: (read_mtx_subset [1] [0] p).nnzero"),
        |image| {
            for (text, reason) in [
                ("1 3 0", "index out of bounds"),
                ("3 0 0", "index out of bounds"),
                ("2 2 2\n2 1 0.5", "count mismatch"),
                ("2 2 1\n1 2 NA", "invalid number"),
                ("2 2 1\n1 3 1.0", "out of range"),
            ] {
                let input = format!("%%MatrixMarket matrix coordinate real general\n{text}\n");
                let err = run_files(image, &[input.as_bytes()]).unwrap_err();
                assert!(
                    matches!(&err, RunError::Abort(msg) if msg.contains(reason)),
                    "{err:?}"
                );
            }
        },
    );
}

#[test]
fn csv_blocks_keep_all_records_in_order_when_the_block_exceeds_the_row_count() {
    let src = r#"my input = csv_matrix(columns=just [1],path 0)
my part state i rows =
    my add acc j =
        if not (rows[j][0] == 1.0*(i+j)): builtin::abort "changed order"
        acc+1
    my k = (0..<builtin::length rows).fold 0 add
    state+[(i,k)]
my many = input.fold_file_blocks 17 [] part
my single = input.fold_file_blocks 1000000000000000000000 [] part
say many.state
say single.state
my key z i id row = if i == 0: id else: z
my found = input.fold_feature_rows 0 "" key
say: found.state == "先頭"+("\r\n港".repeat 67)+"末尾""#;
    with_file(format!("{FILES}{src}"), |image| {
        let mut text = format!("id,x\n\"先頭{}末尾\",0", "\r\n港".repeat(67));
        for row in 1..59 {
            text.push_str(&format!("\r\nr{row},{row}"));
        }
        assert_eq!(
            run_files(image, &[text.as_bytes()]).unwrap(),
            "[(0, 17), (17, 17), (34, 17), (51, 8)]\n[(0, 59)]\ntrue\n"
        );
    });
}
