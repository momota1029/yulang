use super::*;

fn with_book(name: &'static str, test: impl FnOnce(Book) + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(move || test(Book::new(name)))
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn the_paper_combines_packages_without_a_low_level_typeset_import() {
    with_book("packages-notes", |book| {
        let script = book
            .compile(include_str!(
                "../../../../examples/yumark_packages/notes/main.yu"
            ))
            .unwrap();
        let mut reads = Vec::new();
        let mut out = Vec::new();
        script
            .run_with_resources(&mut out, 1024, Host::Native, &["--html".into()], |path| {
                reads.push(path.to_owned());
                Ok(match path {
                    "algebra.bib" => {
                        include_str!("../../../../examples/yumark_packages/notes/algebra.bib")
                    }
                    "data.toml" => {
                        include_str!("../../../../examples/yumark_packages/notes/data.toml")
                    }
                    _ => panic!("unexpected read: {path}"),
                }
                .into())
            })
            .unwrap();
        assert_eq!(reads, ["algebra.bib", "data.toml"]);
        let out = String::from_utf8(out).unwrap();
        let lines = |prefix| {
            out.lines()
                .filter_map(move |line| line.strip_prefix(prefix))
                .collect::<Vec<_>>()
        };
        assert_eq!(
            lines("grid "),
            ["3 項数\t末項\t合計\t1\t1\t1\t2\t3\t4\t3\t5\t9\t4\t7\t16\t5\t9\t25"]
        );
        assert_eq!(lines("citation "), ["sums", "difference", "sums"]);
        // These records enter the compositor in file order. The catalogue
        // gives them their final order when it resolves the citations.
        assert_eq!(
            lines("work "),
            [
                "difference\t[1]\tYulang (2026). Differences of squares. Yumark example notes",
                "sums\t[2]\tYulang (2026). Sums of the first five odd numbers. Yumark example data"
            ]
        );
        assert!(out.contains("anchor table totals\nheading 表1\n"));
        assert!(out.contains("anchor proposition step\nheading 命題1\n"));
        assert!(out.contains("anchor corollary sum\nheading 系2\n"));
        assert_eq!(out.matches("text □\n").count(), 2);
    });
}

#[test]
fn columns_are_transposed_in_input_order() {
    let src = r#"use std::mark::format::*
use std::mark::article::*
use std::mark::table::*
my data = [["x", "0", "1"], ["y", "2", "3"]]
write_article manuscript::get()

...

\table_columns(data)"#;
    let out = commands(src, "table-columns");
    assert!(out.contains("grid 2 x\ty\t0\t2\t1\t3\n"));
}

#[test]
fn table_columns_report_shape_errors_before_indexing_cells() {
    with_book("table-ragged", |book| {
        for (input, message) in [
            (r#"[["x", "0"], ["y"]]"#, "ragged table columns"),
            (r#"[["x"], ["y", "0"]]"#, "ragged table columns"),
            ("[[]]", "empty table column"),
            ("[]", "empty table"),
        ] {
            let src = format!(
                r#"use std::mark::format::*
use std::mark::article::*
use std::mark::table::*
my data = {input}
write_article manuscript::get()

...

\table_columns(data)"#
            );
            let script = book.compile(&src).unwrap();
            let result =
                script.run_with_args(&mut Vec::new(), 512, Host::Native, &["--html".into()]);
            assert!(
                matches!(&result, Err(RunError::Abort(s)) if &**s == message),
                "{input}: {result:?}"
            );
        }
    });
}
