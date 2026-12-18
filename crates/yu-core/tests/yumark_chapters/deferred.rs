use super::*;
use yu_core::typeset::deferred::{Answer, Evaluate, Query};

fn on_stack(run: fn()) {
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn document_runs_once_and_only_the_chosen_queries_are_replayed() {
    on_stack(|| {
        let book = Book::new("defer-vm");
        let script=book.compile(r#"use std::yumark::format::*
use std::yumark::typeset::*
my prefix = if builtin::length (args::get()) == 1: "x" else: "y"
my id1 = builtin::defer_text (\() -> prefix + (layout::here()).show)
my id2 = builtin::defer_text (\() -> if layout::pages() == 1: layout::reference "odd" else: (layout::width "乙").show)
say id1.show
say id2.show
"#).unwrap();
        let mut out = Vec::new();
        let (_, boxes) = script
            .run_with_boxes(&mut out, 512, Host::Native, &["--html".into()])
            .unwrap();
        assert_eq!(out, b"0\n1\n");
        for n in [1, 2, 1] {
            let mut asked = vec![];
            let mut ask = |q, arg: &str| {
                asked.push(q);
                match (q, arg) {
                    (Query::Here | Query::Pages, "") => Ok(Answer::Number(n)),
                    (Query::Reference, "odd") => Ok(Answer::Text("補題1".into())),
                    (Query::Width, "乙") => Ok(Answer::Number(12000)),
                    _ => panic!("unexpected {q:?} {arg}"),
                }
            };
            assert_eq!(boxes.evaluate(0, &mut ask).unwrap(), format!("x{n}"));
            assert_eq!(
                boxes.evaluate(1, &mut ask).unwrap(),
                if n == 1 { "補題1" } else { "12000" }
            );
            assert_eq!(
                asked,
                [
                    Query::Here,
                    Query::Pages,
                    if n == 1 {
                        Query::Reference
                    } else {
                        Query::Width
                    }
                ]
            );
        }
        assert_eq!(
            boxes
                .evaluate(0, &mut |_, _| Err("no page".into()))
                .unwrap_err(),
            "no page"
        );
        assert!(boxes.evaluate(2, &mut |_, _| unreachable!()).is_err());
        assert_eq!(out, b"0\n1\n");
    });
}

#[test]
fn html_does_not_request_page_information_even_for_invalid_targets() {
    on_stack(|| {
        let script = Book::new("defer-html")
            .compile(
                r#"use std::yumark::format::*
use std::yumark::typeset::*
output (manuscript::get())
...
\defer(\() -> layout::reference "absent")
\defer(sample="888",\() -> (layout::page "absent").show)
\defer(sample="x",html="紙面",\() -> "unused")
"#,
            )
            .unwrap();
        let out = output(&script, &["--html".into()]);
        let texts: Vec<_> = out
            .lines()
            .filter_map(|line| line.strip_prefix("text "))
            .filter(|s| !s.trim().is_empty())
            .collect();
        assert_eq!(texts, ["8", "888", "紙面"]);
        assert!(!out.contains("defer "));
    });
}

#[test]
fn deferred_body_cannot_publish_or_request_process_arguments() {
    on_stack(|| {
        let book = Book::new("defer-effects");
        for body in [
            r#"{ say "no"; "x" }"#,
            "(builtin::length (args::get())).show",
        ] {
            let src = format!(
                "use std::yumark::format::*\nuse std::yumark::typeset::*\noutput (manuscript::get())\n...\n\\defer(\\() -> {body})"
            );
            let err = book.error(&src);
            assert!(matches!(err.cause, Cause::Unhandled(_)), "{err:?}");
        }
    })
}
