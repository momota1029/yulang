use super::*;

#[path = "packages.rs"]
mod packages;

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
fn empty_phrase_uses_the_library_span_layout() {
    let src = r#"use std::mark::format::*
use std::mark::typeset::*
my empty() = phrase {items:[],}
say: builtin::length empty().items"#;
    assert_eq!(commands(src, "mark-empty-phrase"), "0\n");
}

#[test]
fn theorem_preserves_reference_families_and_proof_order() {
    let src = include_str!("../../../../examples/yumark_theorem/main.yu");
    let out = commands(src, "mark-article");
    let events: Vec<_> = out
        .lines()
        .filter(|line| {
            line.starts_with("heading ")
                || line.starts_with("anchor ")
                || line.starts_with("ref ")
                || line.starts_with("glue ")
                || matches!(*line, "text 証明　" | "text □")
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
            "glue 1000 * 1 1 0 0 1 keep",
            "text □",
            "anchor theorem square",
            "heading 定理3",
            "text 証明　",
            "ref lemma odd",
            "glue 1000 * 1 1 0 0 1 keep",
            "text □",
        ]
    );
}

#[test]
fn remarks_examples_and_exercises_share_numbers_but_have_distinct_reference_families() {
    let src = r#"use std::mark::format::*
use std::mark::ams::theorem::*
use std::mark::article::*

write_article manuscript::get()

...

\remark_ref("order")、\example_ref("pair")、\exercise_ref("swap")を参照。

\remark:order{順序を区別する。}

\theorem{順序を逆にしても和は変わらない。}

\example:pair{一と二を足す。}

\exercise:swap{順序を逆にして足す。}

\order;と\pair;から\swap;を考える。
"#;
    let out = commands(src, "mark-remarks");
    let events: Vec<_> = out
        .lines()
        .filter(|line| {
            line.starts_with("heading ")
                || line.starts_with("anchor ")
                || line.starts_with("ref ")
                || line.starts_with("auto-ref ")
        })
        .collect();
    assert_eq!(
        events,
        [
            "ref remark order",
            "ref example pair",
            "ref exercise swap",
            "anchor remark order",
            "heading 注意1",
            "heading 定理2",
            "anchor example pair",
            "heading 例3",
            "anchor exercise swap",
            "heading 演習4",
            "auto-ref order",
            "auto-ref pair",
            "auto-ref swap",
        ]
    );
}

#[test]
fn theorem_resets_the_shared_counter_at_chapters_and_sections() {
    let src = r#"use std::yumark::format::*
use std::yumark::typeset::*
use std::mark::ams::theorem::*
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
    assert!(tail.contains("glue 0 * 1 1 0 0 1\n"));
    assert_eq!(tail.matches("text □\n").count(), 1);
}

#[test]
fn theorem_globs_respect_local_definitions() {
    let book = Book::new("mark-scope");
    assert_eq!(
        book.error("say (lemma_ref \"x\")").cause,
        Cause::Unknown("lemma_ref".into())
    );
    for imports in [
        "",
        "use std::mark::ams::theorem::*\nuse std::mark::ams::theorem::*\n",
    ] {
        let src = format!(
            "use std::yumark::format::*\nuse std::yumark::typeset::*\n{imports}my lemma_ref s = s\nmy proof () = \"手元\"\nsay (lemma_ref \"補題\")\nsay (proof())"
        );
        assert_eq!(output(&book.compile(&src).unwrap(), &[]), "補題\n手元\n");
    }
}

#[test]
fn both_standard_paths_open_the_same_renderer_with_explicit_theorems() {
    let out = commands(
        r#"use std::mark::format::*
use std::yumark::format::*
use std::mark::typeset::*
use std::yumark::typeset::*
use std::mark::jlreq::*
use std::mark::ams::math::*
use std::mark::ams::theorem::*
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
fn other_document_packages_do_not_open_statement_commands() {
    let book = Book::new("explicit-theorem");
    let header = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::article::*
use std::mark::jlreq::*
use std::mark::ams::math::*
use std::mark::table::*
use std::mark::bibliography::*
"#;
    for command in ["theorem", "proof"] {
        let src = format!("{header}my hidden = {command}");
        assert_eq!(book.error(&src).cause, Cause::Unknown(command.into()));
    }
}

#[test]
fn theorem_respects_an_explicit_exclusion() {
    let book = Book::new("mark-without");
    let src = r#"use std::mark::format::*
use std::mark::typeset::* without figure
use std::mark::jlreq::*
use std::mark::ams::theorem::* without lemma
my hidden = lemma
"#;
    assert_eq!(book.error(src).cause, Cause::Unknown("lemma".into()));
}

#[test]
fn the_metric_decoder_is_private_even_when_typeset_is_open() {
    let book = Book::new("private-metrics");
    let preamble = "use std::mark::format::*\nuse std::mark::typeset::*\n";
    let call = r#"my xs: list int = builtin::str_decimals ["1","2"]"#;
    for header in ["", preamble] {
        assert!(book.compile(&format!("{header}{call}")).is_err());
    }
    book.write("child.yu", call);
    assert!(book.compile(&format!("{preamble}mod child")).is_err());
}

#[test]
fn cached_metrics_still_check_the_host_and_the_last_field_after_an_edit() {
    let book = Book::new("metric-session");
    let mut session = ManuscriptSession::new(&book.0.join("main.yu"), "paper", "site");
    let preamble = r#"use std::mark::format::*
use std::mark::typeset::*
say "ready"
...
"#;
    let mut args = vec!["--flow".to_owned(), String::new()];
    args.extend(vec!["0".to_owned(); 34]);
    args[2 + 18] = "34".into();
    args[2 + 19] = "34".into();
    for (i, last) in ["+0", "+0", "３", "３", "-000"].into_iter().enumerate() {
        let src = format!("{preamble}本文{i}");
        let (script, reused) = session.compile(src.into(), |_| {}).unwrap();
        assert_eq!(reused, i > 0);
        *args.last_mut().unwrap() = last.into();
        let mut log = vec![];
        let run = script.run_with_args(&mut log, 512, Host::Native, &args);
        if last == "３" {
            assert!(matches!(run, Err(RunError::Abort(s)) if &*s == "invalid metric"));
            assert!(log.is_empty());
        } else {
            run.unwrap();
            assert_eq!(log, b"ready\n");
        }
        assert!(matches!(
            script.run_with_args(&mut Vec::new(), 512, Host::Unsupported, &args),
            Err(RunError::Abort(s)) if s.contains("std::io::args")
        ));
    }
}

#[test]
fn resource_reads_obey_handlers_and_get_fresh_answers_on_each_render() {
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(|| {
            let book = Book::new("mark-resource");
            let src = r#"use std::mark::format::*
use std::mark::typeset::*
my local = catch resource::read "hidden":
    resource::read path, k -> k: "local-" + path
my supplied = resource::read "refs.txt"
output manuscript::get()
...
原稿は\local、\supplied。"#;
            let script = book.compile(src).unwrap();
            let args = &["--html".into()];
            for revision in ["初版", "改訂"] {
                let mut out = Vec::new();
                let mut reads = Vec::new();
                script
                    .run_with_resources(&mut out, 1024, Host::Native, args, |path| {
                        reads.push(path.to_owned());
                        Ok(revision.into())
                    })
                    .unwrap();
                assert_eq!(reads, ["refs.txt"]);
                let output = String::from_utf8(out).unwrap();
                assert!(output.contains("local-hidden"));
                assert!(output.contains(revision));
            }
            let failure =
                script.run_with_resources(&mut Vec::new(), 1024, Host::Native, args, |path| {
                    Err(format!("missing {path}"))
                });
            assert!(matches!(failure, Err(RunError::Abort(s)) if &*s=="missing refs.txt"));
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn only_bundled_templates_can_decode_the_private_reference_rows() {
    let book = Book::new("private-references");
    let preamble = "use std::mark::format::*\nuse std::mark::typeset::*\n";
    for call in [
        r#"my xs = builtin::reference_rows "refs.bib" "" "#,
        r#"my xs = builtin::reference_parts "refs.bib" "$x$" "#,
    ] {
        assert!(book.compile(&format!("{preamble}{call}")).is_err());
        book.write("child.yu", call);
        assert!(book.compile(&format!("{preamble}mod child")).is_err());
    }
}

#[test]
fn a_catalogue_error_describes_only_the_resource_supplied_to_this_render() {
    use std::sync::Arc;

    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(|| {
            let book = Book::new("mark-resource-diagnostics");
            let script = book
                .compile(include_str!("../../../../examples/yumark_sources/main.yu"))
                .unwrap();
            let args = &["--html".into()];
            for input in [
                "@misc{x,title={題📚},\n TITLE={別}}",
                "@misc{x,\n title ? {題}}",
            ] {
                let supplied: Arc<str> = input.into();
                let mut reads = 0;
                let mut site = None;
                let result = script.run_with_resource_diagnostics(
                    &mut Vec::new(),
                    65536,
                    Host::Native,
                    args,
                    |path| {
                        assert_eq!(path, "refs.bib");
                        reads += 1;
                        Ok(supplied.clone())
                    },
                    |path, source, range| {
                        assert_eq!(path, "refs.bib");
                        assert!(Arc::ptr_eq(&supplied, source));
                        site = Some(range);
                    },
                );
                assert!(matches!(result, Err(RunError::Abort(s)) if s.starts_with("refs.bib:")));
                assert_eq!(reads, 1);
                let range = site.unwrap();
                assert_eq!(
                    range.start,
                    input.find("TITLE").or_else(|| input.find('?')).unwrap()
                );

                // One valid MATH table, large enough to bypass the one-answer cache.
                let mut metrics = vec![0; 4097];
                metrics[18] = 34;
                metrics[19] = metrics.len() as i32;
                let mut preview_site = None;
                let result = script.run_preview_with_metrics(
                    &mut Vec::new(),
                    65536,
                    &["--flow".into(), String::new()],
                    &metrics,
                    |path| {
                        assert_eq!(path, "refs.bib");
                        reads += 1;
                        Ok(supplied.clone())
                    },
                    |path, source, range| {
                        assert_eq!(path, "refs.bib");
                        assert!(Arc::ptr_eq(&supplied, source));
                        preview_site = Some(range);
                    },
                );
                assert!(matches!(result, Err(RunError::Abort(s)) if s.starts_with("refs.bib:")));
                assert_eq!(reads, 2);
                assert_eq!(preview_site, Some(range));
            }
            let result = script.run_with_resource_diagnostics(
                &mut Vec::new(),
                65536,
                Host::Native,
                args,
                |_| Ok(include_str!("../../../../examples/yumark_sources/refs.bib").into()),
                |_, _, _| panic!("a repaired source has no diagnostic"),
            );
            assert!(result.is_ok());
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn inline_glue_keeps_independent_orders_and_weights() {
    let out = commands(
        r#"use std::mark::format::*
use std::mark::typeset::*
output manuscript::get()

...

前\glue(stretch=500, stretch_order=2, stretch_weight=3, shrink=100, shrink_order=4, shrink_weight=5, 250)中\hfill()後
"#,
        "inline-glue",
    );
    assert!(out.contains("glue 250 500 2 3 100 4 5\n"));
    assert!(out.contains("glue 0 * 1 1 0 0 1\n"));
}

#[test]
fn amsmath_fraction_styles_and_parentheses_survive_html() {
    let src = include_str!("../../../../notes/verification/yumark-amsmath-fractions.yu");
    let out = commands(src, "amsmath-fractions");
    assert_eq!(out.matches("<mfrac linethickness='0'>").count(), 6);
    assert_eq!(out.matches("<mo>(</mo>").count(), 6);
    assert_eq!(out.matches("<mo>)</mo>").count(), 6);
    assert!(out.contains("<mrow displaystyle='true' scriptlevel='0'><mfrac>"));
    assert!(out.contains("<mrow displaystyle='false' scriptlevel='0'><mfrac>"));
    assert_eq!(out.lines().filter(|s| s.starts_with("inline ")).count(), 3);
}

#[test]
fn blog_method_keeps_structured_metadata_separate_from_the_manuscript() {
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(|| {
            let book = Book::new("blog-method");
            book.write(
                "blog.yu",
                include_str!("../../../../examples/yumark_blog/blog.yu"),
            );
            let src = include_str!("../../../../examples/yumark_blog/main.yu");
            let script = book.compile(src).unwrap();
            let metadata = output(&script, &["--metadata".into()]);
            assert_eq!(
                serde_json::from_str::<serde_json::Value>(&metadata).unwrap(),
                serde_json::json!({
                    "title": "まっすぐな糸で曲線を描く",
                    "date": "2026-12-20",
                    "authors": ["成田てみ"],
                    "categories": ["組版", "Yulang"],
                    "draft": true
                })
            );
            let html = output(&script, &["--html".into()]);
            for text in [
                "text まっすぐな糸で曲線を描く",
                "text 成田てみ",
                "auto-ref star",
                "auto-ref thread",
                "auto-ref envelope",
            ] {
                assert_eq!(html.lines().filter(|s| *s == text).count(), 1, "{text}");
            }
            // Drawing this document would abort when computing the sketch.
            let invalid = book
                .compile(&src.replace("divisions = 12", "divisions = 1"))
                .unwrap();
            assert_eq!(output(&invalid, &["--metadata".into()]), metadata);
            assert!(matches!(
                invalid.run_with_args(&mut Vec::new(), 512, Host::Native, &["--html".into()]),
                Err(RunError::Abort(s)) if &*s == "分割数は 2 から 80 まで"
            ));
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn only_top_level_headings_reset_article_counters() {
    let src = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::article::*
use std::mark::ams::theorem::*

my chart key = figure key "図題": grid [["a"]]
my data_table key = tabular key "表題": grid [["b"]]
write_article manuscript::get()

...

#:start 一
\theorem{主張。}

$$x=1 \label("a")$$

\chart("f")

\data_table("t")

###:gap 飛び
\lemma{補題。}

$$x=2 \label("b")$$

\chart("g")

\data_table("u")

### 続き
#:finish 二
\theorem{結論。}

$$x=3 \label("c")$$

\chart("h")

\data_table("v")

\chapter("book","章")
## 前書き
# 節
## 詳細
本文。
"#;
    let out = commands(src, "article-depth");
    let values = |prefix| {
        out.lines()
            .filter_map(move |line| line.strip_prefix(prefix))
            .collect::<Vec<_>>()
    };
    assert_eq!(
        values("heading "),
        [
            "1　一",
            "定理1.1",
            "図1.1",
            "表1.1",
            "1.0.1　飛び",
            "補題1.2",
            "図1.2",
            "表1.2",
            "1.0.2　続き",
            "2　二",
            "定理2.1",
            "図2.1",
            "表2.1",
            "1　章",
            "1.0.1　前書き",
            "1.1　節",
            "1.1.1　詳細"
        ]
    );
    assert_eq!(values("tag "), ["(1.1)", "(1.2)", "(2.1)"]);
    assert_eq!(
        values("ref-text "),
        [
            "第1節",
            "式(1.1)",
            "第1.0.1節",
            "式(1.2)",
            "第2節",
            "式(2.1)",
            "第1章"
        ]
    );
}

#[test]
fn list_metadata_precedes_the_paragraph_and_resets_between_runs() {
    let src = r#"use std::mark::format::*
use std::mark::article::*
write_article manuscript::get()

...

9. start
   - $x$
   - next
1. last

1. again
after"#;
    let out = commands(src, "list-article");
    let parts: Vec<_> = out
        .lines()
        .filter(|line| line.starts_with("item ") || *line == "list-end")
        .collect();
    assert_eq!(
        parts,
        [
            "item 0 9",
            "item 1 -",
            "item 1 -",
            "item 0 10",
            "list-end",
            "item 0 1",
            "list-end"
        ]
    );
    assert!(out.contains("item 1 -\nparagraph\n"));
    assert!(out.contains("inline ") && !out.contains("display "));
}

#[test]
fn ams_inline_titles_counters_and_math_stay_semantic() {
    const SRC: &str = include_str!("../../../../notes/verification/yumark-ams-sections-figures.yu");
    let text = commands(SRC, "ams-live-divisions");
    for piece in [
        "ref-text Section 1.1\nanchor section space\n",
        "heading Claim 1.1",
        // AMS remarks use an italic label with the shared counter in upright type.
        "style 2 10\nheading Note \nstyle 0 10\ntext 1.2\n",
        "number-ref space",
        "paren-ref rule",
        "tag (1.1)",
        "heading Figure 1",
        "heading 2. ",
        "<mo>[</mo><mfrac linethickness='0'>",
        "<mo>]</mo>",
        "<mfrac>",
    ] {
        assert!(text.contains(piece), "missing {piece:?} in {text}");
    }
}

#[test]
fn ams_article_localizes_statements_references_and_proofs() {
    let text = commands(
        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::ams::article::*
use std::mark::ams::theorem::*

write_article manuscript::get()

...

See \firstclaim, \noteone and \task.

\theorem:firstclaim{A theorem.}

\remark:noteone{A remark.}

\example{An example.}

\exercise:task{An exercise.}

\proof{Done.}
"#,
        "ams-statement-language",
    );
    for heading in ["Theorem 1", "Remark 2", "Example 3", "Exercise 4"] {
        assert!(text.contains(&format!("heading {heading}\n")), "{text}");
    }
    assert!(text.contains("text Proof. "), "{text}");
    assert!(text.contains("auto-ref noteone"));
    assert!(!text.contains("証明"));
}
