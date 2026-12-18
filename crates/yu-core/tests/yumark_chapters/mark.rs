use super::*;

fn commands(src: &'static str, name: &'static str) -> String {
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(move || {
            let book = Book::new(name);
            output(&book.compile(src).unwrap(), &["--html".into()])
        })
        .unwrap()
        .join()
        .unwrap()
}

#[test]
fn article_opens_mark_and_preserves_reference_families_and_proof_order() {
    let src = include_str!("../../../../examples/yumark_theorem/main.yu");
    let out = commands(src, "mark-article");
    let events: Vec<_> = out
        .lines()
        .filter(|line| {
            line.starts_with("heading ")
                || line.starts_with("anchor ")
                || line.starts_with("ref ")
                || matches!(*line, "text 証明　" | "text 　□")
        })
        .collect();
    assert_eq!(
        events,
        [
            "ref theorem square",
            "ref lemma odd",
            "anchor definition parity",
            "heading 定義1",
            "anchor lemma odd",
            "heading 補題2",
            "text 証明　",
            "ref definition parity",
            "text 　□",
            "anchor theorem square",
            "heading 定理3",
            "text 証明　",
            "ref lemma odd",
            "text 　□",
        ]
    );
}

#[test]
fn typeset_opens_mark_and_resets_the_shared_counter_at_chapters_and_sections() {
    let src = r#"use std::yumark::format::*
use std::yumark::typeset::*
output (manuscript::get())
...
\theorem{冒頭。}

\chapter("c","第一章")

\lemma{補題。}

\definition{定義。}

\subsection("s","第一節")

\theorem{$$1=1$$}

\proof{$$1=1$$}
"#;
    let out = commands(src, "mark-typeset");
    let headings: Vec<_> = out
        .lines()
        .filter_map(|s| s.strip_prefix("heading "))
        .collect();
    assert_eq!(
        headings,
        [
            "定理1",
            "1　第一章",
            "補題1.1",
            "定義1.2",
            "1.1　第一節",
            "定理1.1.1"
        ]
    );
    let (_, proof) = out.split_once("text 証明　\n").unwrap();
    let (_, tail) = proof.split_once("paragraph\n").unwrap();
    assert_eq!(tail.matches("text 　□\n").count(), 1);
}

#[test]
fn mark_globs_respect_local_definitions_and_require_a_typesetting_preamble() {
    let book = Book::new("mark-scope");
    assert_eq!(
        book.error("say (lemma_ref \"x\")").cause,
        Cause::Unknown("lemma_ref".into())
    );
    for imports in ["", "use std::mark::*\nuse std::mark::*\n"] {
        let src = format!(
            "use std::yumark::format::*\nuse std::yumark::typeset::*\n{imports}my lemma_ref s = s\nmy proof () = \"手元\"\nsay (lemma_ref \"補題\")\nsay (proof())"
        );
        assert_eq!(output(&book.compile(&src).unwrap(), &[]), "補題\n手元\n");
    }
}

#[test]
fn both_standard_paths_open_the_same_renderer_and_keep_the_mark_prelude() {
    let out = commands(
        r#"use std::mark::format::*
use std::yumark::format::*
use std::mark::typeset::*
use std::yumark::typeset::*
use std::mark::jlreq::*
use std::mark::amsmath::*
output manuscript::get()
...
\lemma:claim{証明に用いる。}

$$:step
underset(3,a) = b
$$

\equation_text(step)[式]
"#,
        "mark-alias",
    );
    assert!(out.contains("anchor lemma claim"));
    assert!(out.contains("anchor equation step"));
    assert!(out.contains("<munder accentunder='false'>"));
    assert!(out.contains("prefix-ref 式\tequation step"));
}

#[test]
fn a_transitive_mark_dependency_respects_an_explicit_exclusion() {
    let book = Book::new("mark-without");
    let src = r#"use std::mark::format::*
use std::mark::typeset::* without figure
use std::mark::jlreq::*
use std::mark::* without lemma
my hidden = lemma
"#;
    assert_eq!(book.error(src).cause, Cause::Unknown("lemma".into()));
}
