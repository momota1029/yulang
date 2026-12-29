use super::*;

fn with_book(name: &'static str, test: impl FnOnce(Book) + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(move || test(Book::new(name)))
        .unwrap()
        .join()
        .unwrap();
}

fn print_commands(book: &Book, src: &str) -> String {
    let mut args = vec!["--flow".to_owned(), String::new()];
    args.extend(vec!["0".to_owned(); 34]);
    args[2 + 18] = "34".into();
    args[2 + 19] = "34".into();
    output(&book.compile(src).unwrap(), &args)
}

#[test]
fn frame_bookmarks_use_full_titles_and_follow_the_appendix() {
    with_book("frame-outline", |book| {
        let src = r#"use std::mark::beamer::theme::*
use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::beamer::*
beamer(size=10, classic=true, manuscript::get())
...

\frame(section="はじめに", short="序")[First]{One.}

\frame[Second]{Two.}

\frame(appendix=true)[More]{Three.}

\frame(section="参考資料")[Last]{Four.}
"#;
        let stream = print_commands(&book, src);
        let frames: Vec<_> = stream
            .split("\nslide-start\n")
            .skip(1)
            .map(|part| {
                part.lines()
                    .find_map(|s| s.strip_prefix("layout bookmark "))
            })
            .collect();
        assert_eq!(
            frames,
            [
                Some("1 はじめに"),
                None,
                Some("1 Appendix"),
                Some("2 参考資料")
            ],
            "{stream}"
        );
    });
}

#[test]
fn hidden_lecture_numbers_keep_destinations_and_nested_counters() {
    with_book("lecture-hidden", |book| {
        let src = r#"use std::mark::lecture::*
use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*
my unit = lesson lecture_notes(numbered=false)
my next = lesson lecture_notes(numbered=true)
jsarticle(custom=true, manuscript::get())
...

\bookmarks(numbered=true, depth=2, open=1)

\bookmark("ℓ¹ 積")

\marked("短い柱"):
    \unit:
        #:intro はじめに

\unit:
    ##:detail 補足

\next:
    #:results 結果

\unlisted("資料"):
    \next:
        #:index 記号

\bibliography_section(compact=true):
    #:sources 文献

    \bibitem("note","1")Example
"#;
        let stream = print_commands(&book, src);
        assert!(stream.contains("layout heading-bookmark 1 記号"));
        assert!(stream.contains("layout bookmark 1 文献"));
        let events: Vec<_> = stream
            .lines()
            .filter(|s| {
                s.starts_with("bookmark ")
                    || s.starts_with("ref-text ")
                    || s.starts_with("heading ")
            })
            .collect();
        assert_eq!(
            events,
            [
                "bookmark 1",
                "ref-text 第1節",
                "heading はじめに",
                "bookmark 2",
                "ref-text 第1.1節",
                "heading 補足",
                "bookmark 1 2",
                "ref-text 第2節",
                "heading 2　結果",
                "heading 記号",
                "heading 文献",
                "heading 1", // Manual bibliography label.
            ]
        );
        #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
        {
            let main = PathBuf::from("main.yu");
            let files = std::collections::HashMap::from([(main.clone(), src.into())]);
            let tex = yu_core::yumark::latex(&main, &files).unwrap();
            for command in [
                r"\refstepcounter{section}",
                r"\refstepcounter{subsection}",
                r"\pdfbookmark[1]{#1}",
                r"\pdfbookmark[2]{#1}",
                r"\lessonhead{はじめに}\label{intro}",
                r"\sublessonhead{補足}\label{detail}",
                r"\parthead{結果}\label{results}",
                r"\texorpdfstring{\ensuremath{\ell}}{ℓ}¹ 積",
                r"\parthead*{記号}\label{index}",
            ] {
                assert!(tex.contains(command), "{command}\n{tex}");
            }
            let (_, after) = tex.split_once(r"\parthead*{記号}").unwrap();
            assert!(after.contains(r"\pdfbookmark[1]{記号}"), "{tex}");
        }
    });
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
fn named_citation_fields_share_one_live_database_with_the_list() {
    with_book("citation-fields", |book| {
        let script = book
            .compile(
                r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::article::*
use std::mark::bibliography::*

my books = read_bib("works.bib")
write_article manuscript::get()

...

\bib_field(books, "k/1+", "author") in \bib_field(books, "k/1+", "year").

\bibliography(books)
"#,
            )
            .unwrap();
        for year in [2024, 2026] {
            let mut reads = 0;
            let mut out = Vec::new();
            script
                .run_with_resources(&mut out, 1024, Host::Native, &["--html".into()], |path| {
                    assert_eq!(path, "works.bib");
                    reads += 1;
                    Ok(format!(
                        "@book{{k/1+, author={{Alice Smith}}, year={{{year}}}, title={{Test}}}}"
                    )
                    .into())
                })
                .unwrap();
            let s = String::from_utf8(out).unwrap();
            assert_eq!(reads, 1);
            assert!(s.contains("text Alice Smith"), "{s}");
            assert!(s.contains(&format!("text {year}")), "{s}");
            assert!(s.contains("work k/1+"), "{s}");
        }
    });
}

#[test]
fn bibtex_titles_retain_inline_runs_in_web_output() {
    with_book("bibtex-runs", |book| {
        let script = book
            .compile(
                r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::article::*
use std::mark::bibliography::*

my books = read_bib("works.bib")
write_article manuscript::get()

...

\bib_field(books, "x", "title")

\bibliography(books)
"#,
            )
            .unwrap();
        let mut out = Vec::new();
        script.run_with_resources(&mut out, 1024, Host::Native, &["--html".into()], |path| {
            assert_eq!(path, "works.bib");
            Ok(r"@book{x,title={An $l_p$ space},note={\href{https://example.org/a--b}{Paper}}}".into())
        }).unwrap();
        let stream = String::from_utf8(out).unwrap();
        assert_eq!(
            stream.matches("<msub><mi>l</mi><mi>p</mi></msub>").count(),
            2,
            "{stream}"
        );
        assert!(stream.contains("work-start x\t[1]\t"), "{stream}");
        assert!(
            stream.contains("web-url https://example.org/a--b\ntext Paper\nend-link\n"),
            "{stream}"
        );
        assert_eq!(stream.matches("end-work\n").count(), 1);
    });
}

#[test]
fn numeric_styles_use_name_parts_and_preserve_protected_title_case() {
    with_book("numeric-styles", |book| {
        let src = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::article::*
use std::mark::bibliography::*

my books = read_bib("works.bib")
write_article manuscript::get()

...

\bib("k")

\bibtex("abbrv", books)
"#;
        for style in ["abbrv", "plain", "jplain", "amsplain", "unsrt"] {
            let script = book.compile(&src.replace("abbrv", style)).unwrap();
            let mut out = Vec::new();
            script
                .run_with_resources(&mut out, 1024, Host::Native, &["--html".into()], |path| {
                    assert_eq!(path, "works.bib");
                    Ok(r"@article{k, author={Doe, John R. and {Math Group}},
                  title={On {AMS} Typesetting}, journal={J}, year={2004},
                  volume={2}, number={3}, pages={4--6}}"
                        .into())
                })
                .unwrap();
            let stream = String::from_utf8(out).unwrap();
            let record = stream
                .lines()
                .find(|s| s.starts_with("work-start k\t"))
                .unwrap();
            assert!(record.contains("On AMS typesetting"), "{record}");
            assert!(record.contains("and Math Group"), "{record}");
            assert_eq!(record.contains("J.~R. Doe"), style == "abbrv", "{record}");
            assert_eq!(record.contains("Vol.~2"), style == "jplain", "{record}");
            assert_eq!(
                record.contains(r"\textbf{2} (2004)"),
                style == "amsplain",
                "{record}"
            );
            assert_eq!(
                stream.contains("work-order k\tDoe"),
                style != "unsrt",
                "{stream}"
            );
        }
    });
}

#[test]
fn isolated_link_targets_share_the_heading_without_extra_lines() {
    with_book("mark-anchor", |book| {
        let prefix = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::{*, anchor}
my topic = heading_style(keep=4, "topic")
ltjsarticle(size=11,parskip=5,manuscript::get())
...

See \jump("one")[first].
"#;
        let render = |anchors: &str| {
            let src = format!(
                "{prefix}\n{anchors}\n\n\\subsubsection_title[Results]\n\n\\anchor(\"inline\") Data.\n\n\\anchor(\"end\")\n"
            );
            let mut args = vec!["--flow".to_owned(), String::new()];
            args.extend(vec!["0".to_owned(); 34]);
            args[2 + 18] = "34".into();
            args[2 + 19] = "34".into();
            output(&book.compile(&src).unwrap(), &args)
        };
        let plain = render("");
        let linked = render("\\anchor(\"one\")\n\n\\anchor(number=\"2\",\"two\")");
        let guide = render(concat!(
            "\\anchor(\"one\")\n\n",
            "\\bookmark(level=2, \"Guide\")\n\n",
            "\\bookmark(level=3, \"Overview\")\n\n\\noindent()"
        ));
        let lines = |s: &str| s.lines().filter(|l| *l == "paragraph").count();
        let title = render("\\topic[Title]");
        let label = render("\\anchor(\"one\")\n\n\\topic[Title]");
        assert_eq!(lines(&title), lines(&label), "{label}");
        assert!(
            label.contains("parent-anchor texpoint point-one"),
            "{label}"
        );
        assert_eq!(lines(&guide), lines(&plain), "{guide}");
        assert!(
            guide.contains("parent-anchor texpoint point-one"),
            "{guide}"
        );
        assert!(guide.contains("layout bookmark 2 Guide"), "{guide}");
        assert!(guide.contains("layout bookmark 3 Overview"), "{guide}");
        assert_eq!(lines(&linked), lines(&plain), "{linked}");
        assert_eq!(
            linked.matches("parent-anchor texpoint").count(),
            2,
            "{linked}"
        );
        assert!(
            linked.contains("ref-text 2\nparent-anchor texpoint point-two"),
            "{linked}"
        );
        for key in ["inline", "end"] {
            assert!(
                linked.contains(&format!("\nanchor texpoint point-{key}")),
                "{linked}"
            );
        }
    });
}

#[test]
fn listing_lines_stay_in_one_block_and_body_spacing_resumes_after_it() {
    with_book("mark-listing", |book| {
        let source = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*
ltjsarticle(size=11,parskip=5,manuscript::get())
...

Before.

```listing Python frame=single shade=3 first=99
a = 1

b = 2
```

After.
"#;
        let mut args = vec!["--flow".to_owned(), String::new()];
        args.extend(vec!["0".to_owned(); 34]);
        args[2 + 18] = "34".into();
        args[2 + 19] = "34".into();
        let out = output(&book.compile(source).unwrap(), &args);
        let (block, rest) = out.split_once("layout callout end").unwrap();
        assert_eq!(block.matches("layout listing-line").count(), 3, "{out}");
        assert_eq!(
            block.matches("layout listing-line first").count(),
            1,
            "{out}"
        );
        assert!(block.contains("a = 1") && block.contains("101"), "{out}");
        assert!(
            rest.contains("After.") && !rest.contains("listing-line"),
            "{out}"
        );
    });
}

#[test]
fn code_tabs_align_from_the_source_column_instead_of_the_line_number() {
    with_book("mark-tabstops", |book| {
        let source = concat!(
            "use std::mark::format::*\nuse std::mark::typeset::*\nuse std::mark::*\n",
            "use std::mark::js::*\nuse std::mark::print::*\n",
            "ltjsarticle(manuscript::get())\n...\n\n",
            "```listing C first=9 tabsize=4\n\t\tfoo\na\tb\tend\n1234\tx\n```\n\n",
            "```listing C\na\tb\n```\n",
        );
        let mut args = vec!["--flow".to_owned(), String::new()];
        args.extend(vec!["0".to_owned(); 34]);
        args[2 + 18] = "34".into();
        args[2 + 19] = "34".into();
        let out = output(&book.compile(source).unwrap(), &args);
        for expected in ["        foo", "a   b   end", "1234    x", "a       b"] {
            assert!(out.contains(expected), "{out}");
        }
    });
}

#[test]
fn run_in_titles_wait_for_text_across_label_and_size_declarations() {
    with_book("mark-pending-runin", |book| {
        let prefix = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::{*, anchor}
ltjsarticle(size=11, parskip=5, manuscript::get())
...

Above.

\paragraph_title[Method]

"#;
        let render = |s: &str| {
            let src = format!("{prefix}{s}\n\nBelow.\n");
            let mut args = vec!["--flow".to_owned(), String::new()];
            args.extend(vec!["0".to_owned(); 34]);
            args[2 + 18] = "34".into();
            args[2 + 19] = "34".into();
            output(&book.compile(&src).unwrap(), &args)
        };
        let out = render(concat!(
            "\\need_lines(7)\n\n\\anchor(\"intro\")\n\n",
            "\\body_font(9)\n\n\\noindent()\n\nFirst paragraph.\n\n\\body_font(10)"
        ));
        assert_eq!(
            out.lines().filter(|l| *l == "paragraph").count(),
            3,
            "{out}"
        );
        assert!(out.contains("parent-anchor texpoint point-intro"), "{out}");
        assert!(out.contains("layout need-lines auto 7"), "{out}");
        assert!(out.contains("layout body 9"), "{out}");
        assert!(out.contains("layout runin-end"), "{out}");
        let next = render("\\section_title[Next section]");
        assert_eq!(
            next.lines().filter(|l| *l == "paragraph").count(),
            4,
            "{next}"
        );
    });
}

#[test]
fn theorem_counters_reset_on_steps_even_when_a_revision_reuses_the_same_number() {
    with_book("mark-revision-counter", |book| {
        let source = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::ams::article::*
use std::mark::print::*
my thm = newtheorem("Theorem", "shared", "section")
my lem = newtheorem("Lemma", "shared", "section")
my note = newtheorem("Note", "note", "document")
amsart(manuscript::get())
...

# First

\thm:
    First.

\note:
    Note one.

\set_counter("section", 4)

\lem:
    Same series.

# Deleted

\add_counter("section", -1)

\thm(ref="replacement"):
    New series.

\note:
    Note two.

\lem:
    Shared.

# Next

\lem:
    Reset.
"#;
        let out = output(&book.compile(source).unwrap(), &["--html".into()]);
        for label in [
            "Theorem 1.1",
            "Note 1",
            "Lemma 4.2",
            "Theorem 4.1",
            "Note 2",
            "Lemma 5.1",
        ] {
            assert!(out.contains(label), "missing {label} in {out}");
        }
        assert_eq!(out.matches("Lemma 4.2").count(), 2, "{out}");
    });
}

#[test]
fn a_chapter_assignment_preserves_the_series_and_an_interlude_keeps_float_counters() {
    with_book("mark-interlude-series", |book| {
        let source = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*
my ex = newtheorem("Exercise", "exercise", "chapter")
ltjsbook(manuscript::get())
...

\chapter_title(numbered=true)[First]

\ex:
    Initial.

\set_counter("chapter", 4)

\ex:
    Another.

\set_counter("table", 2)

\interlude("X")

\ex:
    Local.

\tablecaption(chapter=true):
    Results

\chapter_title(numbered=true)[Next]

\ex:
    Next.

\tablecaption(chapter=true):
    New results
"#;
        let out = output(&book.compile(source).unwrap(), &["--html".into()]);
        for label in [
            "Exercise 1.1",
            "Exercise 4.2",
            "Exercise X.1",
            "表X.3",
            "Exercise 5.1",
            "表5.1",
        ] {
            assert!(out.contains(label), "missing {label} in {out}");
        }
    });
}

#[test]
fn caption_counters_follow_assignments_and_chapter_steps() {
    with_book("mark-caption-steps", |book| {
        let source = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*
ltjsbook(captions="colon", manuscript::get())
...

\chapter_title(numbered=true)[First]

\set_counter("figure", 25)

\set_counter("table", 3)

\figcaption:
    Example

\tablecaption(chapter=true):
    Measurements

\section_title(numbered=true)[Section]

\add_counter("figure", -2)

\add_counter("table", 4)

\figcaption:
    Comparison

\tablecaption(chapter=true):
    Results

\set_counter("chapter", 4)

\tablecaption(chapter=true):
    Appendix data

\chapter_title(numbered=true)[Next]

\tablecaption(chapter=true):
    Other data

\figcaption:
    Last
"#;
        let out = output(&book.compile(source).unwrap(), &["--html".into()]);
        let captions: Vec<_> = out
            .lines()
            .filter_map(|line| line.strip_prefix("heading "))
            .filter(|txt| txt.starts_with(['図', '表']))
            .collect();
        assert_eq!(
            captions,
            ["図26", "表1.4", "図25", "表1.9", "表4.10", "表5.1", "図26"],
            "{out}"
        );
    });
}

#[test]
fn footnote_numbers_follow_the_text_and_explicit_marks_leave_the_counter_alone() {
    with_book("mark-footnotes", |book| {
        let source = concat!(
            "use std::mark::format::*\nuse std::mark::typeset::*\nuse std::mark::*\n",
            "use std::mark::js::*\nuse std::mark::print::*\n",
            "ltjsarticle(manuscript::get())\n...\n\n",
            "Text.\\footnote[First $ x $.] Then.\\footnote(number=7)[Manual.]\n\n",
            "Next.\\footnote[See \\link(\"https://example.org/\")[the paper].]\n"
        );
        let out = output(&book.compile(source).unwrap(), &["--html".into()]);
        let marks: Vec<_> = out
            .lines()
            .filter_map(|l| l.strip_prefix("footnote-start "))
            .collect();
        assert_eq!(marks, ["1", "7", "2"], "{out}");
        assert_eq!(out.matches("footnote-end").count(), 3);
        assert!(
            out.contains("inline ") && out.contains("web-url https://example.org/"),
            "{out}"
        );
    });
}

#[test]
fn scoped_listing_strips_the_block_margin_and_keeps_program_tabs() {
    with_book("mark-nested-code", |book| {
        let source = concat!(
            "use std::mark::format::*\nuse std::mark::typeset::*\nuse std::mark::*\n",
            "use std::mark::js::*\nuse std::mark::print::*\n",
            "ltjsarticle(manuscript::get())\n...\n\n",
            "\\minipage:\n    \\minipage:\n",
            "        ```listing C first=6 tabsize=4 indent=2em sep=5pt\n",
            "        int main() {\n        \treturn 1;\n        }\n        ```\n\n",
            "After.\n",
        );
        let mut args = vec!["--flow".to_owned(), String::new()];
        args.extend(vec!["0".to_owned(); 34]);
        args[2 + 18] = "34".into();
        args[2 + 19] = "34".into();
        let out = output(&book.compile(source).unwrap(), &args);
        assert_eq!(out.matches("layout listing-line").count(), 3);
        let crlf = source.replace('\n', "\r\n");
        let windows = output(&book.compile(&crlf).unwrap(), &args);
        assert_eq!(
            windows.matches("layout listing-line").count(),
            3,
            "{windows}"
        );
        for result in [out, windows] {
            let text: Vec<_> = result
                .lines()
                .filter_map(|line| line.strip_prefix("text "))
                .collect();
            assert_eq!(
                text,
                [
                    "6",
                    "int main() {",
                    "7",
                    "    return 1;",
                    "8",
                    "}",
                    "After."
                ],
                "{result}"
            );
        }
    });
}

#[test]
fn labels_after_the_last_line_of_a_minipage_do_not_add_a_paragraph() {
    with_book("mark-end-label", |book| {
        let source = concat!(
            "use std::mark::format::*\nuse std::mark::typeset::*\nuse std::mark::*\n",
            "use std::mark::js::*\nuse std::mark::print::*\n",
            "ltjsarticle(manuscript::get())\n...\n\n",
            "\\minipage:\n    Last line.\n\n    \\body_font(10)\n\n    \\anchor(\"inside\")\n\n",
            "\\newpage()\n\nSee \\jump(\"inside\")[previous].\n"
        );
        let mut args = vec!["--flow".to_owned(), String::new()];
        args.extend(vec!["0".to_owned(); 34]);
        args[2 + 18] = "34".into();
        args[2 + 19] = "34".into();
        let out = output(&book.compile(source).unwrap(), &args);
        assert_eq!(
            out.lines().filter(|l| *l == "paragraph").count(),
            2,
            "{out}"
        );
        assert!(
            out.contains("anchor texpoint point-inside\nend-tag \n"),
            "{out}"
        );
    });
}

#[test]
fn width_on_an_editable_table_is_relative_to_the_line() {
    with_book("mark-relative-table", |book| {
        let source = r#"use std::mark::format::*
use std::mark::article::*
use std::mark::tabular::{*,table,row}
write_article manuscript::get()

...

\table(width=80)[l,r]:

    \row(above="line")[Left & Right]

    \row(below="line")[ & 3.400]
"#;
        let mut args = vec!["--flow".to_owned(), String::new()];
        args.extend(vec!["0".to_owned(); 34]);
        args[2 + 18] = "34".into();
        args[2 + 19] = "34".into();
        let out = output(&book.compile(source).unwrap(), &args);
        assert!(out.contains("l,r width-80"), "{out}");
        assert!(out.contains("text 3.400"), "{out}");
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

#[test]
fn plain_english_grid_uses_its_own_word_breaks_without_ams_roles() {
    with_book("article-english", |book| {
        let src = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::article::*
article(english=true, balance=line_balance(hyphen=4000, consecutive=12000), manuscript::get())
...

An interval."#;
        let commands = print_commands(&book, src);
        assert!(commands.contains("language-start en\n"));
        assert!(commands.contains("language-end"));
        assert!(commands.contains(" balance=100,4000,12000"));
        assert!(!commands.contains("english-article"));
        let plain = src.replace(
            "english=true, balance=line_balance(hyphen=4000, consecutive=12000), ",
            "",
        );
        let commands = print_commands(&book, &plain);
        assert!(!commands.contains("language-start") && !commands.contains(" balance="));
    });
}

#[test]
fn language_scopes_the_manuscript_and_nested_paragraphs_in_render_order() {
    let src = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::*

my document = manuscript::get()
write_article: language("en", exceptions=["Yu-Mark", "Yulang"], \p -> p.render document)

...

One.

\language("en-US", exceptions=["ex-am-ple"]){Two.

Three.}

Four."#;
    let out = commands(src, "english-language");
    let lines = out
        .lines()
        .filter(|line| line.starts_with("language-") || line.starts_with("text "))
        .collect::<Vec<_>>();
    assert_eq!(
        lines,
        [
            "language-start en",
            "language-start en\tYu-Mark\tYulang",
            "text One.",
            "language-start en-US\tex-am-ple",
            "text Two.",
            "text Three.",
            "language-end",
            "text Four.",
            "language-end",
            "language-end",
        ]
    );
}

#[test]
fn language_rejects_empty_or_tab_delimited_entries_before_serialization() {
    with_book("english-fields", |book| {
        for entry in ["", "abc\\tdef"] {
            let src = format!(
                r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::article::*

write_article manuscript::get()

...

\language("en", exceptions=["{entry}"]){{Word.}}"#
            );
            let script = book.compile(&src).unwrap();
            let result =
                script.run_with_args(&mut Vec::new(), 512, Host::Native, &["--html".into()]);
            assert!(
                matches!(&result, Err(RunError::Abort(s)) if s.contains("hyphenation exception")),
                "{entry:?}: {result:?}"
            );
        }
    });
}

#[test]
fn ams_combines_the_same_article_and_math_declarations_without_leaking_either_way() {
    with_book("ams-modules", |book| {
        let common = "use std::mark::format::*\nuse std::mark::typeset::*\n";
        let article = "use std::mark::ams::article::*\n";
        let math = "use std::mark::ams::math::*\n";
        let both = "use std::mark::ams::*\n";
        let manuscript = "write_article manuscript::get()\n\n...\n\n\\title: A note\n\n# Counting\n\n$binom(n,k)$";
        let render = |imports: &str| {
            let src = format!("{common}{imports}{manuscript}");
            output(&book.compile(&src).unwrap(), &["--html".into()])
        };
        let combined = render(both);
        assert!(combined.contains("language-start en"));
        assert!(combined.contains("<mfrac linethickness='0'>"));
        assert_eq!(combined, render(&format!("{article}{math}")));
        assert_eq!(combined, render(&format!("{both}{article}{math}")));
        assert!(
            book.compile(&format!("{common}{article}{manuscript}"))
                .is_err()
        );
        assert!(
            book.compile(&format!(
                "{common}{math}write_article manuscript::get()\n\n...\n\nTest"
            ))
            .is_err()
        );
        let ordinary = format!("{common}use std::mark::article::*\n{math}{manuscript}");
        let commands = output(&book.compile(&ordinary).unwrap(), &["--html".into()]);
        assert!(!commands.contains("language-start en"));
        assert!(commands.contains("<mfrac linethickness='0'>"));
    });
}

#[test]
fn journal_defaults_precede_the_title_and_columns_follow_it() {
    with_book("journal-defaults", |book| {
        let prefix = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::article::*
use std::mark::journal::*
write_journal manuscript::get()

...

"#;
        let mut args = vec!["--flow".to_owned(), String::new()];
        args.extend(vec!["0".to_owned(); 34]);
        args[2 + 18] = "34".into();
        args[2 + 19] = "34".into();
        let render = |setup: &str| {
            let src = format!("{prefix}{setup}\\title: Front\n\nBody\n");
            let script = book.compile(&src).unwrap();
            let print = output(&script, &args);
            print
                .lines()
                .filter(|s| {
                    s.starts_with("paper ") || s.starts_with("columns ") || s.starts_with("text ")
                })
                .map(str::to_owned)
                .collect::<Vec<_>>()
        };
        let defaults = render("");
        assert!(defaults[0].starts_with("paper "));
        assert_eq!(&defaults[1..], ["text Front", "columns 20 17", "text Body"]);
        let columns = render("\\two_columns(9, 7)\n\n");
        assert_eq!(columns[0], defaults[0]);
        assert_eq!(&columns[1..], ["columns 9 7", "text Front", "text Body"]);
        let paper = render("\\page_setup(stock(a4(36, 1), {}))\n\n");
        assert!(paper[0].starts_with("paper "));
        assert_ne!(paper[0], defaults[0]);
        assert_eq!(&paper[1..], ["text Front", "text Body"]);
    });
}
