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
