#![cfg(all(feature = "pdf", feature = "syntax", not(target_family = "wasm")))]

use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use yu_core::yumark::tex_map::{Request, verify};

fn draft(tex: &str) -> Value {
    let section = tex.find(r"\section{Test}").unwrap();
    let result = Request {
        source: tex.into(),
        section: Some(section),
        path: None,
        draft_path: None,
    }
    .convert()
    .unwrap();
    let yu = result["source"].as_str().unwrap();
    verify(&result["map"], tex, yu).unwrap();
    result
}

fn part<'a>(source: &'a str, v: &Value, prefix: &str) -> &'a str {
    let at = |key| v[format!("{prefix}{key}")].as_u64().unwrap() as usize;
    &source[at("start")..at("end")]
}

#[test]
fn split_and_aligned_keep_distinct_environments_and_live_equation_labels() {
    let tex = r"\begin{document}
\section{Test}
\begin{equation}\label{pair}\begin{split}x&=a\\&=b\end{split}\end{equation}
\begin{equation}\begin{aligned}x&=a\\&=b\end{aligned}\end{equation}
\[\begin{split}x+y\\&=w\end{split}\]
\eqref{pair}
\end{document}";
    let d = draft(tex);
    let yu = d["source"].as_str().unwrap();
    let f = d["map"]["math"]["formulas"].as_array().unwrap();
    assert_eq!(f.len(), 3, "{yu}");
    assert_eq!(
        part(yu, &f[0], "yu_"),
        "$$:eq_pair\n    split(x & =a; & =b)\n$$"
    );
    assert_eq!(
        part(yu, &f[1], "yu_"),
        "$$\n    aligned(x & =a; & =b) \\numbered\n$$"
    );
    assert_eq!(part(yu, &f[2], "yu_"), "$$ split(x+y; & =w) $$");
    assert!(yu.contains(r"\ref:eq_pair"), "{yu}");
    let tex = render_latex(yu);
    assert_eq!(tex.matches(r"\begin{equation}").count(), 2, "{tex}");
    assert_eq!(tex.matches(r"\begin{split}").count(), 2, "{tex}");
    assert_eq!(tex.matches(r"\begin{aligned}").count(), 1, "{tex}");
    assert!(tex.contains(r"\end{split}\label{eq_pair}"), "{tex}");
    assert!(tex.contains("    x + y \\\\\n    & = w"), "{tex}");
}

#[test]
fn nested_aligned_continuations_retain_their_tabs() {
    let d = draft(
        r"\section{Test}
\[g=\begin{aligned}x&=f(1.25,y)\\ &\leq z\\&=w\end{aligned}\]",
    );
    let source = d["source"].as_str().unwrap();
    let formula = &d["map"]["math"]["formulas"][0];
    assert!(!formula["reason"].is_string(), "{d}");
    let yu = part(source, formula, "yu_");
    assert!(
        yu.contains("aligned(") && yu.matches('&').count() == 3,
        "{yu}"
    );
    let tex = render_latex(source);
    assert!(
        tex.contains("x & = f(1.25, y)") && tex.contains(r"& \leq z") && tex.contains("& = w"),
        "{tex}"
    );
}

#[test]
fn colored_table_cells_use_editable_labels_and_distinct_interrow_space() {
    let tex = render_latex(
        r#"use std::mark::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::format::*
use std::mark::print::*
use std::mark::tabular::{*, table, row}
my warm_fill = (244, 231, 204)
amsart(manuscript::get())
...

\table[l,c]:
    \row(gap=1.0, space_after=2.0)[\colorbox(strut=true, warm_fill)[Peak] & $ x $]

    \row[Second & $ y $]
"#,
    );
    for expected in [
        r"\usepackage{xcolor}",
        r"\usepackage{booktabs}",
        r"\colorbox[RGB]{244,231,204}{\strut Peak}",
        r"\addlinespace[5.66929bp]",
        r"\\[2.83465bp]",
    ] {
        assert!(tex.contains(expected), "missing {expected} in {tex}");
    }
}

#[test]
fn unlabelled_equations_advance_the_live_counter_without_a_synthetic_key() {
    let tex = r"\begin{document}
\section{Test}
\begin{equation}a=1\end{equation}
\[b=2\]
\begin{equation}\begin{aligned}c&=3\\d&=4\end{aligned}\end{equation}
\begin{equation}\label{last}e=5\end{equation}
\end{document}";
    let d = draft(tex);
    let yu = d["source"].as_str().unwrap();
    let f = d["map"]["math"]["formulas"].as_array().unwrap();
    assert_eq!(f.len(), 4, "{yu}");
    assert_eq!(part(yu, &f[0], "yu_"), "$$\n    a=1 \\numbered\n$$");
    assert!(!part(yu, &f[1], "yu_").contains(r"\numbered"));
    assert!(
        part(yu, &f[2], "yu_").starts_with("$$\n    aligned("),
        "{yu}"
    );
    assert!(part(yu, &f[2], "yu_").ends_with(" \\numbered\n$$"));
    assert!(part(yu, &f[3], "yu_").starts_with("$$:eq_last"));
    assert_eq!(yu.matches(r"\numbered").count(), 2);
    let tex = render_latex(yu);
    assert_eq!(tex.matches(r"\begin{equation}").count(), 3, "{tex}");
    assert_eq!(tex.matches(r"\begin{equation*}").count(), 1, "{tex}");
    assert_eq!(tex.matches(r"\label{eq_").count(), 1, "{tex}");
    assert!(tex.contains(r"\begin{aligned}"), "{tex}");
}

#[test]
fn a_display_consumes_source_indentation_but_preserves_explicit_spacing() {
    let tex = r"\newcommand{\R}{\mathbb{R}}
\begin{document}
\section{Test}
Before
    \[ x=1 \] % an annotation
        After $\R$ then $y$ and more.

Second \[ z \]~kept.

Last \[ z \]\ kept.
\end{document}"
        .replace('\n', "\r\n");
    let result = draft(&tex);
    let yu = result["source"].as_str().unwrap();
    assert!(
        yu.contains("Before\n\n$$ ") && yu.contains(" $$\n\nAfter $"),
        "{yu}"
    );
    assert!(yu.contains(" $ then $ y $ and more."), "{yu}");
    assert_eq!(yu.matches(" $$\n\n\u{a0}kept.").count(), 2, "{yu}");
    let formulas = result["map"]["math"]["formulas"].as_array().unwrap();
    assert_eq!(formulas.len(), 5);
    assert_eq!(part(&tex, &formulas[1], ""), r"$\R$");
    assert_eq!(part(yu, &formulas[1], "yu_"), "$ bb(R) $");
    let used = &formulas[1]["uses"][0];
    assert_eq!(part(&tex, used, ""), r"\R");
    assert_eq!(part(yu, used, "yu_"), "bb(R)");
}

const INPUT: &str = r"\newcommand{\metric}[1]{d^{#1}_{\R}}
\renewcommand{\R}{\mathbb{R}}
\DeclareMathOperator{\supp}{supp}
\newcommand{\unused}{X}
% \renewcommand{\R}{z}
\begin{document}
\section{Test}
あ $\metric{x}$ と $\metric{x}$。 $\unused+\unknown$。

\begin{theorem}
See \cite[$x$ and $x$]{abc}.
\begin{equation}
\label{nested}
\supp(\R)
\end{equation}
\end{theorem}

\begin{equation}
\label{ok}
\metric{p}=\R
\end{equation}
\eqref{ok}
\end{document}";

#[test]
fn generated_functions_are_ordered_and_every_call_maps_to_the_exact_token() {
    let tex = INPUT.replace('\n', "\r\n");
    let d = draft(&tex);
    let yu = d["source"].as_str().unwrap();
    assert!(yu.contains(r"my metric arg = '$d^(\arg;)_(bb(R))$"));
    let m = &d["map"]["math"];
    let defs = m["definitions"].as_array().unwrap();
    assert_eq!(
        defs.iter()
            .map(|v| v["name"].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["metric", "supp"]
    );
    assert_eq!(defs[0]["arity"], 1);
    assert_eq!(
        part(&tex, &defs[0], ""),
        r"\newcommand{\metric}[1]{d^{#1}_{\R}}"
    );
    assert_eq!(defs[0]["uses"][0]["name"], "R");
    assert!(!yu.contains("my unused "));
    let f = m["formulas"].as_array().unwrap();
    assert_eq!(f.len(), 7);
    for x in &f[..2] {
        assert_eq!(part(&tex, x, ""), r"$\metric{x}$");
        assert_eq!(part(yu, x, "yu_"), "$ metric(x) $");
        assert_eq!(x["uses"][0]["name"], "metric");
    }
    assert_eq!(f[2]["reason"], r"unsupported command: \unknown");
    assert!(part(yu, &f[2], "yu_").starts_with(r"\literal("));
    for x in &f[3..5] {
        assert!(x.get("reason").is_none());
        assert_eq!(part(&tex, x, ""), "$x$");
        assert_eq!(part(yu, x, "yu_"), "$ x $");
    }
    assert_eq!(f[5]["kind"], "equation");
    assert_eq!(f[6]["kind"], "equation");
    assert_eq!(f[5]["item"], 2);
    assert!(part(yu, &f[6], "yu_").starts_with("$$:eq_ok"));
    assert!(yu.contains(r"\ref:eq_ok;"));
    for entry in defs.iter().chain(f) {
        for u in entry["uses"].as_array().unwrap() {
            let name = u["name"].as_str().unwrap();
            assert_eq!(part(&tex, u, ""), format!("\\{name}"));
            assert_eq!(part(yu, u, "yu_"), if name == "R" { "bb(R)" } else { name });
        }
    }
}

#[test]
fn article_locators_remain_editable_arguments() {
    let tex = r"\documentclass[11pt]{article}
\begin{document}
\section{Test}
See \cite[Thm.~2--3]{abc} and \cite[$x$]{abc}.
\end{document}";
    let d = draft(tex);
    let source = d["source"].as_str().unwrap();
    assert!(
        source.contains("\\bib_at(\"abc\", \"Thm.\u{a0}2–3\")"),
        "{source}"
    );
    // The optional locator must still be inside the same citation
    // when this manuscript is exported to a coauthor.
    assert!(source.contains(r#"\bib_note("abc")[$ x $]"#), "{source}");
    let formulas = d["map"]["math"]["formulas"].as_array().unwrap();
    assert_eq!(formulas.len(), 1);
    assert_eq!(part(tex, &formulas[0], ""), "$x$");
    assert_eq!(part(source, &formulas[0], "yu_"), "$ x $");
    let latex = render_latex(source);
    assert!(latex.contains(r"\cite[$ x $]{abc}."), "{latex}");
    assert_eq!(latex.matches(r"\bibitem{abc}").count(), 1);
}

#[test]
fn latin_section_signs_share_a_citation_note_with_inline_math() {
    let tex = r"\documentclass{amsart}
\begin{document}
\section{Test}
See \S 6 and \cite[\S6 (i)--(iv)]{abc}.
By \cite[\textsection{}3$\frac12$.3, \S 4]{abc} and \cite[§5]{abc}.
Also \cite[\Section{}6]{abc}.
\end{document}";
    let d = draft(tex);
    let yu = d["source"].as_str().unwrap();
    assert!(
        yu.contains(r#"See \section_sign;6 and \bib_note("abc")[\section_sign;6 (i)–(iv)]"#),
        "{yu}"
    );
    assert!(
        yu.contains(r#"\bib_note("abc")[\section_sign;3$ frac(1,2) $.3, \section_sign;4]"#),
        "{yu}"
    );
    assert!(yu.contains(r#"\bib_at("abc", "§5")"#), "{yu}");
    assert_eq!(yu.matches(r"\section_sign;").count(), 4, "{yu}");
    let formulas = d["map"]["math"]["formulas"].as_array().unwrap();
    assert_eq!(formulas.len(), 1);
    assert_eq!(part(tex, &formulas[0], ""), r"$\frac12$");
    assert_eq!(part(yu, &formulas[0], "yu_"), "$ frac(1,2) $");
    let latex = render_latex(yu);
    assert!(latex.contains(r"\cite[\S6 (i)--(iv)]{abc}"), "{latex}");
    assert!(
        latex.contains(r"\cite[\S3$ \frac{1}{2} $.3, \S4]{abc}"),
        "{latex}"
    );
}

#[test]
fn mixed_article_note_preserves_the_citation_and_its_individual_math_sites() {
    let d = draft(
        r"\documentclass{amsart}
\begin{document}
\section{Test}
By \cite[Section~3\(\frac12\).20, pp.~143--144]{abc}:
the same \cite[$x$ and $y$]{abc} applies.
Also \cite[\unknown{$z$}]{abc}.",
    );
    let source = d["source"].as_str().unwrap();
    assert!(
        source.contains("\\bib_note(\"abc\")[Section\u{a0}3$ frac(1,2) $.20, pp.\u{a0}143–144];:"),
        "{source}"
    );
    assert!(
        source.contains(r#"\bib_note("abc")[$ x $ and $ y $]"#),
        "{source}"
    );
    assert!(
        source.contains(r#"\bib("abc") (\literal("\\unknown{$z$}"))"#),
        "{source}"
    );
    let formulas = d["map"]["math"]["formulas"].as_array().unwrap();
    assert_eq!(formulas.len(), 4);
    assert_eq!(part(source, &formulas[0], "yu_"), "$ frac(1,2) $");
    assert_eq!(part(source, &formulas[3], "yu_"), "$z$");
    assert_eq!(formulas[3]["reason"], "citation locator");
    let latex = render_latex(source);
    assert!(
        latex.contains(r"\cite[Section~3$ \frac{1}{2} $.20, pp.~143--144]{abc}:"),
        "{latex}"
    );
    assert!(latex.contains(r"\cite[$ x $ and $ y $]{abc}"), "{latex}");
}

#[test]
fn ams_limit_names_use_the_same_operator_on_both_sides() {
    let d = draft(
        r"\documentclass{amsart}
\begin{document}
\section{Test}
\[\liminf_{n\to\infty} x_n \leq \limsup_{n\to\infty} x_n\]
Also $\injlim_i A_i$ and $\projlim_i B_i$.",
    );
    let yu = d["source"].as_str().unwrap();
    let tex = render_latex(yu);
    for name in ["lim inf", "lim sup", "inj lim", "proj lim"] {
        assert!(yu.contains(&format!("limits(\"{name}\")")), "{yu}");
        assert!(
            tex.contains(&format!("\\{}_", name.replace(' ', ""))),
            "{tex}"
        );
    }
    assert!(!tex.contains(r"\operatorname"), "{tex}");
}

#[test]
fn punctuation_after_a_citation_never_opens_an_indented_argument() {
    let tex = r"\documentclass[11pt]{article}
\begin{document}
\section{Test}
By \cite[Introduction]{paper}:
\[x=y\]

Also \cite{second}:

Another \cite{third}; then \cite{fourth}.
\end{document}";
    let result = draft(tex);
    let source = result["source"].as_str().unwrap();
    for part in [
        r#"\bib_at("paper", "Introduction");:"#,
        r#"\bib("second");:"#,
        r#"\bib("third");;"#,
        r#"\bib("fourth")."#,
    ] {
        assert!(source.contains(part), "missing {part}\n{source}");
    }
    let tex = render_latex(source);
    for fragment in [
        r"\cite[Introduction]{paper}:",
        r"\cite{second}:",
        r"\cite{third};",
    ] {
        assert!(tex.contains(fragment), "missing {fragment}\n{tex}");
    }
}

#[test]
fn locators_render_only_plain_text_and_inline_formulas() {
    let tex = r"\newcommand{\R}{\mathbb{R}}
\begin{document}
\section{Test}
See \cite[Definition~3$\frac12$.1, p.~113]{abc,xyz} and \cite[p.~113]{abc}.
Also \cite[(補足~\(\R\))]{xyz}.";
    let d = draft(tex);
    let yu = d["source"].as_str().unwrap();
    assert!(
        yu.contains(
            "\\bib(\"abc\")\\bib(\"xyz\")（Definition\u{a0}3$ frac(1,2) $.1, p.\u{a0}113）"
        )
    );
    assert!(yu.contains("\\bib_at(\"abc\", \"p.\u{a0}113\")"));
    assert!(yu.contains("\\bib_note(\"xyz\")[(補足\u{a0}$ bb(R) $)]"));
    let formulas = d["map"]["math"]["formulas"].as_array().unwrap();
    assert_eq!(formulas.len(), 2);
    assert_eq!(part(tex, &formulas[0], ""), r"$\frac12$");
    assert_eq!(part(yu, &formulas[0], "yu_"), "$ frac(1,2) $");
    assert_eq!(part(tex, &formulas[1], ""), r"\(\R\)");
    assert_eq!(part(yu, &formulas[1], "yu_"), r"$ bb(R) $");
    let u = &formulas[1]["uses"][0];
    assert_eq!(part(tex, u, ""), r"\R");
    assert_eq!(part(yu, u, "yu_"), "bb(R)");
}

#[test]
fn bibliography_keys_may_contain_slashes_and_plus_signs() {
    let d = draft(r"\begin{document}\section{Test}See \cite{call/01+}.");
    assert!(
        d["source"]
            .as_str()
            .unwrap()
            .contains(r#"\bib("call/01+")"#)
    );
    assert_eq!(d["map"]["citation_keys"], json!(["call/01+"]));
}

#[test]
fn prose_and_citation_details_stay_editable_without_opening_comments() {
    let tex = r"\begin{document}
\section{Test}
\subsection{``係数''と複素/Fock空間}
See ``metric'' and \cite[Chapter~3 1/2]{abc}, \cite[{Theorem 3.10}]{xyz}.
Also \cite[{Lemma $x$}]{def}.";
    let d = draft(tex);
    let yu = d["source"].as_str().unwrap();
    assert!(yu.contains("“係数”と複素/Fock空間"), "{yu}");
    assert!(yu.contains("See “metric”"));
    assert!(yu.contains("\\bib_at(\"abc\", \"Chapter\u{a0}3 1/2\")"));
    assert!(yu.contains(r#"\bib_at("xyz", "Theorem 3.10")"#));
    assert!(yu.contains(r#"\bib_note("def")[Lemma $ x $]"#));
    let latex = render_latex(yu).replace('\n', " ");
    assert!(latex.contains(r"\cite[Theorem 3.10]{xyz}"), "{latex}");
    assert!(latex.contains(r"\cite[Lemma $ x $]{def}"), "{latex}");
    assert!(!yu.contains(r"\literal"));
    let protected = draft(
        r"\begin{document}
\section{Test}
See // not a comment and /* not a block */.

``incomplete",
    );
    let source = protected["source"].as_str().unwrap();
    assert!(source.contains(r#"\literal("See // not a comment and /* not a block */.")"#));
    assert!(source.contains(r#"\literal("``incomplete")"#));
}

#[test]
fn unsupported_locator_stays_literal_with_each_original_formula_mapped() {
    let tex = r"\newcommand{\unused}{X}
\begin{document}
\section{Test}
See \cite[\unknown{$x$ and $x$}]{abc}.
Also \cite[$\unused$ and $\unknown$]{abc}, \cite[$$x$$]{abc}.";
    let d = draft(tex);
    let yu = d["source"].as_str().unwrap();
    assert!(yu.contains(r#"\bib("abc")（\literal("\\unknown{$x$ and $x$}")）"#));
    assert!(yu.contains(r#"\bib("abc")（\literal("$\\unused$ and $\\unknown$")）"#));
    assert!(yu.contains(r#"\bib("abc")（\literal("$$x$$")）"#));
    assert!(
        d["map"]["math"]["definitions"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    let f = d["map"]["math"]["formulas"].as_array().unwrap();
    assert_eq!(f.len(), 5);
    for x in f {
        assert_eq!(x["reason"], "citation locator");
        assert_eq!(x["uses"], json!([]));
    }
    for x in &f[..2] {
        assert_eq!(part(tex, x, ""), "$x$");
        assert_eq!(part(yu, x, "yu_"), "$x$");
    }
    assert_ne!(f[0]["start"], f[1]["start"]);
    assert_ne!(f[0]["yu_start"], f[1]["yu_start"]);
}

#[test]
fn unsupported_calls_do_not_leak_partial_definitions_or_change_bindings() {
    let tex = r"\newcommand{\A}{\B}
\newcommand{\B}{\A}
\newcommand{\mu}{x}
\renewcommand{\mu}{y}
\newcommand{\bad}[2]{#1+#2}
\newcommand{\sq}[1]{#1^2}
\newcommand{\grouped}[1]{{#1}^2}
\newcommand{\frac}[1][x]{#1}
\begin{document}
\section{Test}
$\A$ $\mu$ $\bad{x}{y}$ $\sq{a+b}$ $\sq{p}$ $\grouped{a+b}$ $\frac12$
$\begin{array}{r}x\end{array}$ \(\unknown\) \[y\] $$x$$
\begin{equation}
\label{bad}
\unknown
\end{equation}
\ref{bad}";
    let d = draft(tex);
    let index = &d["map"]["math"];
    assert_eq!(index["definitions"].as_array().unwrap().len(), 2);
    let fs = index["formulas"].as_array().unwrap();
    assert_eq!(fs.len(), 12);
    for (x, reason) in fs.iter().zip([
        r"cyclic macro: \A",
        r"ambiguous macro: \mu",
        r"unsupported macro: \bad",
        r"ambiguous argument: \sq",
        "",
        "",
        r"unsupported macro: \frac",
        "",
        r"unsupported command: \unknown",
        "",
        "",
        r"unsupported command: \unknown",
    ]) {
        assert_eq!(x["reason"].as_str().unwrap_or(""), reason);
        if !reason.is_empty() {
            assert_eq!(x["uses"], json!([]));
        }
    }
    let yu = d["source"].as_str().unwrap();
    assert!(yu.contains(r#"array("r"; x)"#), "{yu}");
    assert!(!yu.contains(r"\ref:"));
}

#[test]
fn the_old_index_is_optional_and_corrupt_math_is_rejected_even_when_rehashed() {
    let d = draft(INPUT);
    let yu = d["source"].as_str().unwrap();
    let mut old = d["map"].clone();
    old.as_object_mut().unwrap().remove("math");
    assert!(verify(&old, INPUT, yu).is_ok());
    old["math"] = Value::Null;
    assert!(verify(&old, INPUT, yu).is_err());
    for (pointer, value) in [
        ("/definitions/0/arity", json!(0)),
        ("/definitions/0/uses", json!([])),
        ("/formulas/0/item", json!(0)),
        ("/formulas/0/kind", json!("equation")),
        ("/formulas/0/uses/0/name", json!("R")),
        ("/formulas/1/yu_start", json!(u64::MAX)),
        ("/formulas/0/start", json!(INPUT.find('あ').unwrap() + 1)),
        ("/formulas/2/reason", json!("")),
    ] {
        let mut map = d["map"].clone();
        let m = &mut map["math"];
        *m.pointer_mut(pointer).unwrap() = value;
        assert_eq!(verify(&map, INPUT, yu), Err("math index changed"));
        let m = &mut map["math"];
        m.as_object_mut().unwrap().remove("revision");
        m.sort_all_objects();
        m["revision"] = json!(format!("{:x}", Sha256::digest(m.to_string().as_bytes())));
        assert!(verify(&map, INPUT, yu).is_err(), "{pointer}");
    }
}

#[test]
fn nested_and_conditional_declarations_are_not_promoted_to_global_values() {
    let d = draft(
        r"\newcommand{\outer}{
\newcommand{\inside}{x}
}
\iffalse
\renewcommand{\mu}{y}
\fi
\newcommand{\ok}{z}
\begin{document}
\section{Test}
$\mu$ and $\inside$ and $\ok$.
\begin{verbatim}
$\ok$
\end{verbatim}",
    );
    let math = &d["map"]["math"];
    assert_eq!(math["definitions"].as_array().unwrap().len(), 1);
    assert_eq!(math["definitions"][0]["name"], "ok");
    assert_eq!(math["formulas"].as_array().unwrap().len(), 3);
    assert_eq!(math["formulas"][0]["reason"], r"unsupported macro: \mu");
    assert_eq!(math["formulas"][1]["reason"], r"unsupported macro: \inside");
}

#[test]
fn cached_dependencies_still_have_a_transitive_size_bound() {
    let mut tex = String::from("\\newcommand{\\A}{x}\n");
    for i in b'B'..=b'T' {
        let p = (i - 1) as char;
        tex.push_str(&format!("\\newcommand{{\\{}}}{{\\{p}+\\{p}}}\n", i as char));
    }
    tex.push_str("\\section{Test}\n$\\D$ and $\\T$.");
    let d = draft(&tex);
    assert_eq!(d["map"]["math"]["formulas"][1]["reason"], "math limit");
    assert_eq!(d["map"]["math"]["definitions"].as_array().unwrap().len(), 4);
}

#[test]
fn remarks_and_exercises_render_without_numbering_starred_examples() {
    let tex = r"\section{Test}
\begin{rem}\label{obs}See $\int_0^1 x$.\end{rem}
\begin{example*}Check $\sum_{i=1}^n x_i$.\end{example*}
\begin{exercise}Recall \ref{obs}.\end{exercise}";
    let d = draft(tex);
    let yu = d["source"].as_str().unwrap();
    assert!(yu.contains(r"\remark:rem_obs{"), "{yu}");
    assert!(yu.contains(r"\ref:rem_obs;"));
    assert!(yu.contains(r"\exercise{") && !yu.contains(r"\example{"));
    assert!(yu.contains("例　Check"));
    assert!(
        d["map"]["math"]["formulas"]
            .as_array()
            .unwrap()
            .iter()
            .all(|f| f["reason"].is_null())
    );
}

#[test]
fn full_frame_import_preserves_styles_and_each_formula_span() {
    let tex = r"\documentclass[aspectratio=169,10pt]{beamer}
\setbeamersize{text margin left=.7cm,text margin right=8mm}
\begin{document}
\begin{frame}{Title}
\small
\begin{enumerate}
\item First $x$.
\item Again $x$.
\end{enumerate}
\end{frame}
\begin{frame}{Two columns}
\begin{columns}
\column{.48\textwidth}Left
\column{.48\textwidth}Right
\end{columns}
\end{frame}
\end{document}";
    let d = Request {
        source: tex.into(),
        section: None,
        path: Some("talk.tex".into()),
        draft_path: Some("talk.yu".into()),
    }
    .convert_document()
    .unwrap();
    let yu = d["source"].as_str().unwrap();
    verify(&d["map"], tex, yu).unwrap();
    assert!(yu.contains("use std::mark::beamer::*"));
    assert!(
        yu.contains("write_configured 10 20 23 4 manuscript::get()"),
        "{yu}"
    );
    assert_eq!(yu.matches(r"\fit(9)").count(), 2, "{yu}");
    assert_eq!(yu.matches(r"\place(").count(), 2);
    assert!(yu.contains("1． First") && yu.contains("2． Again"));
    let math = d["map"]["math"]["formulas"].as_array().unwrap();
    assert_eq!(math.len(), 2);
    for f in math {
        assert_eq!(part(tex, f, ""), "$x$");
        assert_eq!(part(yu, f, "yu_"), "$ x $");
    }
}

#[test]
fn successful_formulas_propagate_imports_and_size_review_through_their_macros() {
    let tex = r"\newcommand{\A}{\bigl(\dfrac12\bigr)}
\newcommand{\B}{\A}
\begin{document}
\section{Test}
あ $\B + \binom nk$.

$\tfrac12+\unknown$.

$\left\|x\right\|$.";
    let d = draft(tex);
    let yu = d["source"].as_str().unwrap();
    assert!(yu.contains("use std::mark::ams::math::{*, binom, dfrac}\n"));
    assert!(yu.contains("my A = '$(dfrac(1,2))$"));
    let items = &d["map"]["items"];
    assert_eq!(items[1]["review"], json!(["automatic delimiter size"]));
    assert_eq!(items[2]["review"], json!(["literal TeX"]));
    assert!(items[3]["review"].is_null());
    let fs = &d["map"]["math"]["formulas"];
    assert_eq!(part(yu, &fs[0], "yu_"), r"$ \B;+binom(n,k) $");
    assert_eq!(part(tex, &fs[0]["uses"][0], ""), r"\B");
    assert_eq!(part(yu, &fs[0]["uses"][0], "yu_"), "B");
    assert_eq!(fs[1]["reason"], r"unsupported command: \unknown");
    assert_eq!(part(yu, &fs[2], "yu_"), "$ lr(|| x ||) $");
}

#[test]
fn shadowed_commands_and_control_symbols_do_not_gain_builtin_meanings() {
    let tex = r"\renewcommand{\alpha}{x}
\renewcommand{\bigr}{x}
\renewcommand{\dfrac}[1]{#1}
\renewcommand{\|}{x}
\def\,{x}
\begin{document}
\section{Test}
$\boldsymbol{\alpha}$ $\bigl(x\bigr)$ $\dfrac{y}$ $\|x\|$ $x\,y$";
    let d = draft(tex);
    let yu = d["source"].as_str().unwrap();
    assert!(!yu.contains("std::mark::ams::math"));
    let fs = &d["map"]["math"]["formulas"];
    assert_eq!(fs[0]["reason"], r"invalid argument: \boldsymbol");
    assert_eq!(fs[1]["reason"], r"shadowed delimiter: \bigr");
    assert_eq!(part(yu, &fs[2], "yu_"), "$ dfracFn(y) $");
    assert_eq!(fs[3]["reason"], r"unsupported macro: \|");
    assert_eq!(fs[4]["reason"], r"unsupported macro: \,");
}

#[test]
fn explicit_ams_imports_and_escaped_number_sign_render_together() {
    let d = draft(
        r"\section{Test}
$\dfrac12+\binom nk+\|x\|+\# A$",
    );
    let yu = d["source"].as_str().unwrap();
    assert!(
        yu.contains("$ dfrac(1,2)+binom(n,k)+|| x ||+hash A $"),
        "{yu}"
    );
    let text = render_latex(yu);
    assert!(text.contains(r"\Vert x \Vert"), "{text}");
    assert!(text.contains(r"\#"), "{text}");
    assert!(!text.contains(r"\text{\#}"), "{text}");
}

#[test]
fn ungrouped_parameter_consumed_by_a_command_requires_one_token() {
    let tex = r"\newcommand{\hatarg}[1]{\widehat#1}
\newcommand{\fracarg}[1]{\dfrac#1z}
\newcommand{\grouped}[1]{\widehat{#1}}
\begin{document}
\section{Test}
$\hatarg{xy}$ $\fracarg{xy}$ $\grouped{xy}$ $\hatarg{x}$ $\hatarg{\alpha}$";
    let d = draft(tex);
    let yu = d["source"].as_str().unwrap();
    let fs = &d["map"]["math"]["formulas"];
    assert_eq!(fs[0]["reason"], r"ambiguous argument: \hatarg");
    assert_eq!(fs[1]["reason"], r"ambiguous argument: \fracarg");
    assert_eq!(part(yu, &fs[2], "yu_"), "$ grouped(x y) $");
    assert_eq!(part(yu, &fs[3], "yu_"), "$ hatarg(x) $");
    assert_eq!(part(yu, &fs[4], "yu_"), "$ hatarg(α) $");
    assert!(!yu.contains("std::mark::ams::math"));
}

#[test]
fn shadowed_control_symbol_keeps_the_next_declaration_on_the_same_line() {
    let tex = r"\renewcommand{\|}{x}\renewcommand{\downarrow}{z}
\begin{document}
\section{Test}
$\|x\|$ $\downarrow$";
    let d = draft(tex);
    let yu = d["source"].as_str().unwrap();
    let m = &d["map"]["math"];
    assert_eq!(m["formulas"][0]["reason"], r"unsupported macro: \|");
    assert_eq!(part(yu, &m["formulas"][1], "yu_"), r"$ \downarrow; $");
    assert_eq!(
        part(tex, &m["definitions"][0], ""),
        r"\renewcommand{\downarrow}{z}"
    );
}

#[test]
fn reference_wrappers_follow_their_argument_and_require_a_unique_converted_label() {
    let tex = r"\newcommand{\seeit}[1]{\hyperref[#1]{\textsf{(\ref*{#1})}}}
\newcommand{\fixed}[1]{\hyperref[else]{\ref*{#1}}}
\newcommand{\more}[1]{\ref{#1} too}
\begin{document}
\section{Test}
\seeit{a} \fixed{a} \more{a} \seeit{b} \seeit{absent}
\begin{equation}\label{a}x\end{equation}
\begin{equation}\label{b}\unknown\end{equation}";
    let d = draft(tex);
    let yu = d["source"].as_str().unwrap();
    assert_eq!(yu.matches(r"\ref:eq_a;").count(), 1);
    for name in ["fixed{a}", "more{a}", "seeit{b}", "seeit{absent}"] {
        assert!(yu.contains(name));
    }
    let shadow = draft(&format!("\\renewcommand{{\\ref}}[1]{{x}}\n{tex}"));
    assert!(!shadow["source"].as_str().unwrap().contains(r"\ref:"));
}

#[test]
fn inner_products_are_identified_by_the_whole_definition_not_the_name() {
    let tex = r"\newcommand{\pair}[2]{\langle #1, #2 \rangle}
\newcommand{\ip}[2]{\langle #2,#1\rangle}
\begin{document}
\section{Test}
one\quad two\qquad three $\pair hk\qquad \pair{f(a,b)}{k_i}$ $\ip hk$";
    let d = draft(tex);
    let yu = d["source"].as_str().unwrap();
    assert!(yu.contains(r"one\glue(1000)two\glue(2000)three"));
    assert!(yu.contains("$ inner(h,k)wide inner(f(a,b),k_i) $"), "{yu}");
    let fs = &d["map"]["math"]["formulas"];
    for u in fs[0]["uses"].as_array().unwrap() {
        assert_eq!(part(tex, u, ""), r"\pair");
        assert_eq!(part(yu, u, "yu_"), "inner");
        assert_eq!(u["inner"], json!([0, tex.find('\n').unwrap()]));
    }
    assert_eq!(fs[1]["reason"], r"unsupported macro: \ip");
}

#[test]
fn inner_calls_cannot_be_omitted_or_redirected_in_a_rehashed_map() {
    let tex = r"\newcommand{\ip}[2]{\langle#1,#2\rangle}
\section{Test}
$\text{inner(x) texmA;}\ip{\ip ab}c$";
    let d = draft(tex);
    assert_eq!(
        d["map"]["math"]["formulas"][0]["uses"]
            .as_array()
            .unwrap()
            .len(),
        2
    );
    for (pointer, value) in [
        ("/formulas/0/uses/1/inner", json!([0, 2])),
        ("/formulas/0/uses", json!([])),
    ] {
        let mut map = d["map"].clone();
        let m = &mut map["math"];
        *m.pointer_mut(pointer).unwrap() = value;
        m.as_object_mut().unwrap().remove("revision");
        m.sort_all_objects();
        m["revision"] = json!(format!("{:x}", Sha256::digest(m.to_string().as_bytes())));
        assert!(verify(&map, tex, d["source"].as_str().unwrap()).is_err());
    }
}

#[test]
fn color_wrappers_require_a_whole_scoped_body_and_known_colors() {
    let tex = r"\definecolor{paper}{HTML}{CCFFA0}
\definecolor{pen}{RGB}{19, 71, 63}
\newcommand{\spot}[1]{\mathord{\begingroup\setlength{\fboxsep}{2.5pt}\colorbox{paper}{\color{pen}$\bm{#1}$}\endgroup}}
\newcommand{\result}[1]{\begingroup\setlength{\fboxsep}{6pt}\colorbox{paper}{\color{pen}$\displaystyle #1$}\endgroup}
\newcommand{\ip}[2]{\langle #1,#2\rangle}
\begin{document}
\section{Test}
$\spot{\ip hk}\coloneqq a\qquad b\eqqcolon\result{a,b}$";
    let d = draft(tex);
    let yu = d["source"].as_str().unwrap();
    assert!(yu.contains("highlight {ink:rgb {red:19, green:71, blue:63}, fill:rgb {red:204, green:255, blue:160}, pad:2500, heavy:true, display:false} arg"),"{yu}");
    assert!(yu.contains("pad:6000, heavy:false, display:true} arg"));
    assert!(
        yu.contains("spot(inner(h,k)):=a wide b=:result(lr(a,b))"),
        "{yu}"
    );
    let output = render_latex(yu);
    assert!(
        output.contains(r"\colorbox[RGB]{204,255,160}")
            && output.contains(r"\color[RGB]{19,71,63}")
    );
    assert!(
        output.contains(r"\bm{") && output.contains(r"\coloneqq") && output.contains(r"\eqqcolon")
    );
    for changed in [
        tex.replace("19, 71", "256, 71"),
        tex.replace("CCFFA0", "unknown"),
        tex.replace("2.5pt", "2em"),
        tex.replace(r"\bm{#1}", r"\bm{#1} + x"),
        tex.replace(r"\endgroup}", r"\endgroup\unknown}"),
        tex.replace(r"\begingroup", "").replace(r"\endgroup", ""),
    ] {
        let failed = draft(&changed);
        assert!(
            failed["map"]["math"]["formulas"][0]["reason"].is_string(),
            "{changed}"
        );
        assert!(
            failed["map"]["math"]["definitions"]
                .as_array()
                .unwrap()
                .is_empty()
        );
    }
}

#[test]
fn aligned_equation_keeps_one_label_and_native_annotations() {
    let tex = r"\section{Test}
\begin{equation}\label{step}
\begin{aligned}
\underbrace{a+b}_{c}&\coloneqq \Big(x+y\Big)\\
&\xrightarrow{f}\left\{z\middle|z>0\right\}
\end{aligned}
\end{equation}
\eqref{step}";
    let d = draft(tex);
    let yu = d["source"].as_str().unwrap();
    assert!(
        yu.contains("$$:eq_step")
            && yu.contains("aligned(underbrace(a+b,text=c) & :=")
            && yu.contains(r"\ref:eq_step"),
        "{yu}"
    );
    assert!(
        yu.contains("xrightarrow(f)") && yu.contains("brace.l z middle(bar) z>0 brace.r"),
        "{yu}"
    );
    let latex = render_latex(yu);
    assert!(
        latex.contains(r"\underbrace") && latex.contains(r"\middle|"),
        "{latex}"
    );
    for bad in [
        tex.replace("aligned}", "aligned}[l]"),
        tex.replace(r"\xrightarrow", r"\xrightarrow[k"),
        tex.replace(r"\Big)", r"\big)"),
    ] {
        assert!(
            draft(&bad)["map"]["math"]["formulas"][0]["reason"].is_string(),
            "{bad}"
        );
    }
}

#[test]
fn boxed_and_two_sided_arrows_round_trip_and_keep_both_macro_sites() {
    let tex = r"\newcommand{\A}{a}
\newcommand{\B}{b}
\section{Test}
\[\boxed{\frac{x}{y}}\xrightarrow[i]{n}z\xleftarrow[j]{m}w\]
\[x\xrightarrow[\A]{k}y\xrightarrow[i]{\B}z\xrightarrow[\A]{\B}w\]";
    let d = draft(tex);
    let yu = d["source"].as_str().unwrap();
    assert!(
        yu.contains("boxed(frac(x,y))")
            && yu.contains("xrightarrow(n,i)")
            && yu.contains("xleftarrow(m,j)"),
        "{yu}"
    );
    let uses = d["map"]["math"]["formulas"][1]["uses"].as_array().unwrap();
    assert_eq!(uses.len(), 4, "{yu}");
    for (site, name) in uses.iter().zip(["A", "B", "A", "B"]) {
        assert_eq!(part(tex, site, ""), format!(r"\{name}"));
        assert_eq!(part(yu, site, "yu_"), name);
    }
    let latex = render_latex(yu);
    assert!(
        latex.contains(r"\boxed{\frac{x}{y}}") && latex.contains(r"\xrightarrow[{i}]{n}"),
        "{latex}"
    );
}

fn render_latex(yu: &str) -> String {
    render_latex_media(yu, None)
}

fn render_latex_media(yu: &str, media: Option<&str>) -> String {
    use std::{path::PathBuf, thread};
    use yu_core::yumark::latex;
    let main = PathBuf::from("main.yu");
    let mut files = std::collections::HashMap::from([(main.clone(), yu.into())]);
    if let Some(hint) = media {
        files.insert(".yumark-media".into(), hint.into());
    }
    thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(move || latex(&main, &files))
        .unwrap()
        .join()
        .unwrap()
        .unwrap_or_else(|e| panic!("{e}\n{yu}"))
}

#[test]
fn jsarticle_keeps_the_latin_face_and_the_url_break_policy() {
    let yu = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*
jsarticle(manuscript::get())
...
Hölder と Café 誌。 \code("drafts/notes_en.tex")
"#;
    let plain = render_latex(yu);
    assert!(
        plain.contains(r"\nolinkurl{drafts/notes_en.tex}"),
        "{plain}"
    );
    for extra in ["{lmodern}", "{fontenc}", "xurl"] {
        assert!(!plain.contains(extra), "{plain}");
    }
    let extended = render_latex(&yu.replace("Hölder", "Ð Đ Ą Þ"));
    for piece in [
        r"\usepackage[T1,OT1]{fontenc}",
        r"\DeclareTextSymbolDefault{\DH}{T1}",
        r"\DeclareTextSymbolDefault{\DJ}{T1}",
        r"\DeclareTextAccentDefault{\k}{T1}",
        r"\DeclareTextSymbolDefault{\TH}{T1}",
    ] {
        assert!(extended.contains(piece), "{extended}");
    }
    assert!(!extended.contains("{lmodern}"), "{extended}");
    let opt_in = render_latex(&yu.replace("jsarticle(", "jsarticle(modern=true, xurl=true, "));
    for piece in [
        r"\usepackage[T1]{fontenc}",
        r"\usepackage{lmodern}",
        r"\usepackage{xurl}",
    ] {
        assert_eq!(opt_in.matches(piece).count(), 1, "{opt_in}");
    }
}

#[test]
fn jsarticle_abstract_stays_on_its_side_of_the_title() {
    let start = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
jsarticle(size=11, manuscript::get())
...
"#;
    let summary = r#"\abstract(name="概要"):
    距離 $ d $ を調べる。

    二つ目の段落。"#;
    let title = r"\title: 表題";
    let legacy = r#"\summary_block("summary-title"):
    概要

\summary_block("summary"):
    距離 $ d $ を調べる。

    二つ目の段落。"#;
    for (a, b, before) in [(summary, title, true), (title, summary, false)] {
        let source = format!("{start}\n{a}\n\n{b}\n\n本文\n");
        let tex = render_latex(&source);
        assert_eq!(tex, render_latex(&source.replace(summary, legacy)));
        let position = tex.find(r"\maketitle").unwrap();
        let open = tex.find(r"\begin{abstract}").unwrap();
        let close = tex.find(r"\end{abstract}").unwrap();
        assert!(open < close && close < tex.find("本文").unwrap(), "{tex}");
        assert_eq!(close < position, before, "{tex}");
        assert_eq!(open < position, before, "{tex}");
        assert!(tex[open..close].contains("二つ目の段落。"));
        assert!(!tex.contains(r"\renewcommand{\abstractname}"), "{tex}");
        assert_eq!(tex.matches(r"\begin{abstract}").count(), 1);
    }
    let other = legacy.replace("概要", "配付用の案内");
    let tex = render_latex(&format!("{start}\n{other}\n\n本文"));
    assert!(
        tex.contains("配付用の案内") && !tex.contains(r"\begin{abstract}"),
        "{tex}"
    );
    let tex = render_latex(&format!(
        "{start}\n{}\n\n本文",
        summary.replace("概要", "要約")
    ));
    assert!(tex.contains(r"\renewcommand{\abstractname}{要約}"), "{tex}");
    assert!(tex.contains(r"\begin{abstract}"), "{tex}");
    assert!(!tex.contains(r"\maketitle"), "{tex}");
    let columns = start.replace("size=11", "size=11, columns=2");
    let tex = render_latex(&format!("{columns}\n{title}\n\n{summary}\n"));
    assert!(
        tex.find(r"\end{abstract}").unwrap() < tex.find(r"\maketitle").unwrap(),
        "{tex}"
    );
    let inline = summary.replace("name=", "column=true, name=");
    let tex = render_latex(&format!("{columns}\n{title}\n\n{inline}\n"));
    assert!(
        tex.find(r"\begin{abstract}").unwrap() > tex.find(r"\maketitle").unwrap(),
        "{tex}"
    );
    let old = legacy
        .replace("summary-title", "section-star")
        .replace("\"summary\"", "\"summary-column\"");
    assert_eq!(tex, render_latex(&format!("{columns}\n{title}\n\n{old}\n")));
}

#[test]
fn jsbook_keeps_the_class_abstract_list_and_following_paragraph_boundary() {
    let source = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
jsbook(size=11, manuscript::get())
...

前置き。

\abstract(name=""):
    本文をまとめる。

解説を始める。"#;
    let tex = render_latex(source);
    assert!(tex.contains("前置き。\n\\begin{abstract}"), "{tex}");
    assert!(tex.contains("\\end{abstract}\n解説"), "{tex}");
    assert!(!tex.contains(r"\newenvironment{abstract}"));
    assert!(!tex.contains(r"\abstractname"));
    let next = source.replace("解説", "\\new_paragraph()\n\n解説");
    let tex = render_latex(&next);
    assert!(tex.contains("\\end{abstract}\n\n解説"), "{tex}");
}

#[test]
fn lecture_index_shares_widths_and_keeps_the_link_on_its_original_field() {
    let yu = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*
my entry = index_row(page=0.075, symbol=0.285)
my final_entry = index_row(symbol=0.26, tail=3.5)
jsarticle(custom=true, manuscript::get())
...

#:intro 準備

\link_to("intro")[準備] p.\page_number:intro;

\textcolor(34,92,143)[\scriptsize[p.\page_number:intro;]]

\entry[p.\page_ref:intro;][\link_to("intro")[$ x $]][記号　一覧][A]

\entry[p.\page_ref:intro;][$ y $][結果][B]

\final_entry[$ z $][\link_to("intro")[証明]][C][\page_ref:intro;]
"#;
    let tex = render_latex(yu);
    assert_eq!(tex.matches(r"\newcommand{\indexrow}").count(), 1, "{tex}");
    assert_eq!(tex.matches(r"\indexrow{").count(), 2, "{tex}");
    for part in [
        r"\makebox[0.075\linewidth][l]{#1}%",
        r"\makebox[0.285\linewidth][l]{#2}%",
        r"\hyperref[intro]{準備} p.\pageref*{intro}",
        r"{\scriptsize \textcolor[RGB]{34,92,143}{p.\pageref*{intro}}}",
        r"\indexrow{p.\pageref{intro}}{\hyperref[intro]{$ x $}}{記号",
        r"一覧}{A}",
        r"\newcommand{\indexrowA}[4]",
        r"\makebox[3.5em][r]{#4}",
        r"\indexrowA{$ z $}{\hyperref[intro]{証明}}{C}{\pageref{intro}}",
    ] {
        assert!(tex.contains(part), "missing {part} in {tex}");
    }
}

#[test]
fn lecture_title_keeps_its_byline_and_date_in_one_center() {
    let yu = r#"use std::mark::lecture::*
use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*
my headline = lecture_title lecture_notes(numbered=true)
jsarticle(custom=true, manuscript::get())
...

\center:
    \headline: 速度と距離

    \vspace(2)

    \body_font(12)

    著者

    \body_font(10)

    \vspace(1.5)

    \small[草稿]

\body_font(9)

本文
"#;
    let tex = render_latex(yu);
    assert_eq!(tex.matches(r"\begin{center}").count(), 1, "{tex}");
    let (title, body) = tex.split_once(r"\end{center}").unwrap();
    let (headline, rest) = title.split_once(r"{\large 著者\par}").unwrap();
    assert!(headline.contains(r"速度と距離\par}"), "{tex}");
    assert_eq!(headline.matches(r"\vspace{").count(), 1);
    assert!(rest.contains(r"\vspace{") && rest.contains("草稿"), "{tex}");
    assert!(body.contains(r"\small") && body.contains("本文"), "{tex}");
}

#[test]
fn operator_arg_and_an_argument_with_a_comma_cannot_inject_a_host_argument() {
    let d = draft(
        r"\newcommand{\id}[1]{{#1}}
\section{Test}
$\arg; \id{x,y}+\dfrac{x,y}{z}+\begin{bmatrix}x&\vec v\\0&\frac{a,b}{c}\end{bmatrix}$",
    );
    let yu = d["source"].as_str().unwrap();
    assert!(yu.contains(r#"op("arg");"#), "{yu}");
    assert!(yu.contains("id(x comma y)"), "{yu}");
    assert!(yu.contains("dfrac(x comma y,z)"), "{yu}");
    assert!(yu.contains("bmat(x,arrow(v); 0,frac(a comma b,c))"), "{yu}");
    let export = render_latex(yu);
    assert!(
        export.contains(r"\begin{bmatrix}") && export.contains(r"\end{bmatrix}"),
        "{export}"
    );
    assert!(export.contains(r"\arg"), "{export}");
    assert!(export.contains(r"\dfrac{x, y}{z}"), "{export}");
    assert!(export.contains(r"\frac{a, b}{c}"), "{export}");
}

#[test]
fn a_line_initial_array_belongs_to_its_display_not_a_standalone_environment() {
    for (open, close) in [(r"\[", r"\]"), ("$$", "$$")] {
        let tex = format!(
            r"\section{{Test}}
before
{open}
\begin{{array}}{{l}}
x,y\\
z
\end{{array}}
{close}
\begin{{equation}}
x+y
\end{{equation}}"
        );
        let d = draft(&tex);
        assert!(
            d["source"]
                .as_str()
                .unwrap()
                .contains("$$ stack(x,y; z) $$")
        );
        let bad = tex.replace("{l}", "{ll}");
        let d = draft(&bad);
        let fs = &d["map"]["math"]["formulas"];
        assert_eq!(fs[0]["reason"], "missing array cell");
        assert_eq!(fs[1]["kind"], "equation");
        assert!(part(&bad, &fs[0], "").ends_with(close));
    }
}

#[test]
fn multiline_wrappers_keep_the_original_definition_bytes_and_scope() {
    let tex = r"\definecolor{a}{HTML}{000000}
\definecolor{b}{RGB}{200,210,220}
\newcommand{\ip}[2]{% a comment with a closing brace }
  \langle #1,
  #2 \rangle}
\newcommand{\focus}[1]{%
  \begingroup
  \setlength{\fboxsep}{2pt}%
  \colorbox{b}{\color{a}$\bm{#1}$}%
  \endgroup
}
\newcommand{\X}{x}
\section{Test}
$\focus{\ip h\X}$"
        .replace('\n', "\r\n");
    let d = draft(&tex);
    let math = &d["map"]["math"];
    let f = &math["formulas"][0];
    assert!(f["reason"].is_null(), "{f}");
    assert_eq!(
        f["uses"][1]["inner"],
        json!([
            tex.find(r"\newcommand{\ip}").unwrap(),
            tex.find("\r\n\\newcommand{\\focus}").unwrap()
        ])
    );
    assert!(part(&tex, &math["definitions"][0], "").ends_with("\\endgroup\r\n}"));
    assert_eq!(part(&tex, &f["uses"][2], ""), r"\X");
}

#[test]
fn unnumbered_alignment_keeps_wide_gaps_and_the_original_call_offsets() {
    let tex = r"\newcommand{\A}{a}
\section{Test}
\begin{align*}
 &\A = b\\
 &\qquad\le c .
\end{align*}";
    let d = draft(tex);
    let yu = d["source"].as_str().unwrap();
    assert!(yu.contains("&wide≤c.") && !yu.contains("$$:"), "{yu}");
    let display = &d["map"]["math"]["formulas"][0];
    assert_eq!(display["kind"], "display");
    assert_eq!(part(tex, &display["uses"][0], ""), r"\A");
    assert_eq!(part(yu, &display["uses"][0], "yu_"), "A");
    assert!(render_latex(yu).contains(r"\qquad"));
    let bad = draft(&tex.replace(r"\le", r"\unknown"));
    assert!(bad["map"]["math"]["formulas"][0]["reason"].is_string());
}

#[test]
fn italic_normal_cancel_and_complement_are_native_math() {
    let d = draft(
        r"\section{Test}
$\mathit{hi}\smallsetminus\mathnormal{ab}\complement\cancel{x+y}$",
    );
    let yu = d["source"].as_str().unwrap();
    assert!(
        yu.contains("italic(hi)") && yu.contains("normal(ab)") && yu.contains("cancel(x+y)"),
        "{yu}"
    );
    assert!(!yu.contains(r"\literal("));
    let latex = render_latex(yu);
    assert!(
        latex.contains(r"\usepackage{cancel}") && latex.contains(r"\cancel{x + y}"),
        "{latex}"
    );
    assert!(
        latex.contains(r"\complement") && latex.contains(r"\setminus"),
        "{latex}"
    );
}

#[test]
fn sans_keeps_a_single_scope_across_scripts_and_nested_alphabets() {
    let source = r"\section{Test}
Maps $\mathsf{x_i+y+\mathcal{P}}$ and $\mathsf{\frac{A}{2}+\mathbb{R}}$.
An override $\mathsf{x+\mathnormal{ABC}}$.
The word $\mathsf{Cov}$ stays a word.";
    let d = draft(source);
    let yu = d["source"].as_str().unwrap();
    for expr in ["sans(x_i+y+cal(P))", "sans(frac(A,2)+bb(R))", "sans(Cov)"] {
        assert!(yu.contains(expr), "{yu}");
    }
    let latex = render_latex(yu);
    for expr in [
        r"\mathsf{x_{i} + y + \mathcal{P}}",
        r"\mathsf{\frac{A}{2} + \mathbb{R}}",
        r"\mathsf{x + \mathnormal{ABC}}",
        r"\mathsf{Cov}",
    ] {
        assert!(latex.contains(expr), "{latex}");
    }
    assert_eq!(latex.matches(r"\mathsf{").count(), 4, "{latex}");
}

#[test]
fn native_alphabets_and_annotation_keep_the_local_macro_meaning() {
    for (definition, expected, export) in [
        (r"\mathcal{N}", "cal(N)", r"\mathcal{N}"),
        (r"\mathbb N", "bb(N)", r"\mathbb{N}"),
        (r"\mathcal{DM}", "cal(DM)", r"\mathcal{DM}"),
        (r"\mathsf{Cov}", "sans(Cov)", r"\mathsf{Cov}"),
        (r"\mathfrak{su}", "frak(su)", r"\mathfrak{su}"),
    ] {
        let tex = format!(
            r"\newcommand{{\N}}{{{definition}}}
\newcommand{{\R}}{{\mathbb R}}
\section{{Test}}
$\N\to\R$ and $x\xmapsto[i]{{n}}y$."
        );
        let d = draft(&tex);
        let yu = d["source"].as_str().unwrap();
        assert!(
            yu.contains(expected) && yu.contains("bb(R)") && yu.contains("xmapsto(n,i)"),
            "{yu}"
        );
        assert!(!yu.contains("texm") && !yu.contains(r"\literal("), "{yu}");
        let latex = render_latex(yu);
        assert!(latex.contains(export), "{latex}");
        assert!(latex.contains(r"\xmapsto[{i}]{n}"), "{latex}");
    }
}

#[test]
fn slide_links_share_the_label_even_with_an_intervening_pause() {
    let yu = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::slides::*
use std::mark::print::*
write_beamer manuscript::get()

...

\slide[Start]{

\slide_link("destination")[Proof]

\pause()

Details.

}

\slide[Result]{

\slide_label("destination")

Done.

}
"#;
    let latex = render_latex(yu);
    let (key, tail) = latex
        .split_once(r"\hyperref[")
        .unwrap_or_else(|| panic!("{latex}"))
        .1
        .split_once(']')
        .unwrap();
    assert!(tail.contains(&format!(r"\label{{{key}}}")), "{latex}");
    assert!(tail.contains("Proof"), "{latex}");
}

#[test]
fn word_ties_are_distinct_from_fixed_spaces_and_literal_tildes() {
    let yu = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::print::*
use std::mark::ams::article::*
amsart(manuscript::get())
...

A B and A B and A~B

a\thinspace()b\medspace()c\thickspace()d\enspace()e\quad()f\qquad()g

\code("left")\allowbreak()\code("right")
"#;
    let latex = render_latex(yu);
    assert!(
        latex.contains(r"\texttt{left}\allowbreak{}\texttt{right}"),
        "{latex}"
    );
    assert!(latex.contains("A~B and A B and A"), "{latex}");
    assert_eq!(latex.matches("A~B").count(), 1, "{latex}");
    // Fixed spaces use their ordinary LaTeX commands. The space after
    // a control word is a delimiter, leaving the following letter intact.
    assert!(
        latex.contains(r"a\,b\:c\;d\enspace e\quad f\qquad g"),
        "{latex}"
    );
}

#[test]
fn gathered_punctuation_round_trips_without_creating_another_row() {
    let d = draft(
        r"\section{Test}
\[\begin{gathered}x;y\\z\end{gathered}\]",
    );
    let yu = d["source"].as_str().unwrap();
    assert!(yu.contains("gathered(x semicolon y; z)"), "{yu}");
    let tex = render_latex(yu);
    let body = tex
        .split_once(r"\begin{gathered}")
        .unwrap()
        .1
        .split_once(r"\end{gathered}")
        .unwrap()
        .0;
    assert_eq!(body.matches(r"\\").count(), 1, "{tex}");
    assert!(body.contains("x; y"), "{tex}");
}

#[test]
fn grouped_equations_preserve_row_gaps_and_keep_nested_rows_separate() {
    let tex = render_latex(
        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

xearticle(manuscript::get())
...

$$ cases(a & x>0, rowgap(0.4em), b & x<=0) $$

$$ aligned(c & =1; rowgap(-2); d & = gathered(x; rowgap(3); y); & = 5) $$

$$ split(e & =3; rowgap(1mm); & =4) $$
"#,
    );
    for option in [r"\\[0.4em]", r"\\[-2pt]", r"\\[3pt]", r"\\[1mm]"] {
        assert_eq!(tex.matches(option).count(), 1, "{tex}");
    }
    for kind in ["cases", "aligned", "split", "gathered"] {
        assert_eq!(
            tex.matches(&format!(r"\begin{{{kind}}}")).count(),
            1,
            "{tex}"
        );
    }
    assert_eq!(tex.matches(r"\begin{equation*}").count(), 3, "{tex}");
    assert!(!tex.contains("rowgap"), "{tex}");
}

#[test]
fn arrays_preserve_empty_cells_rules_alignment_and_explicit_row_gaps() {
    let tex = render_latex(
        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

jsarticle(manuscript::get())
...

$$
array("c|lr"; & i in J & i in K; hline; t & 1 & 2; rowgap(2); t_0 & 3 & 4)
$$

$$
array("@l|cc@"; a & b & c; rowgap(-1mm); u & colspan(2; v+w); rowgap(-0.2em); t & 1 & 2)
$$

$$
array("c@c@c"; array("r"; a; b) & quad => quad & array("l"; c; d))
$$
"#,
    );
    for part in [
        r"\begin{array}{c|lr}",
        r"{} &",
        r"\\ \hline",
        r"\\[2pt]",
        r"\begin{array}{@{}l|cc@{}}",
        r"\\[-1mm]",
        r"\multicolumn{2}{c}",
        r"\\[-0.2em]",
        r"\begin{array}{c@{}c@{}c}",
        r"\end{array}",
    ] {
        assert!(tex.contains(part), "missing {part} in {tex}");
    }
    assert!(!tex.contains(r"\begin{align"), "{tex}");
}

#[test]
fn aligned_rows_can_share_a_right_brace_without_losing_the_relation() {
    let tex = render_latex(
        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

jsarticle(sans_tags=true, manuscript::get())
...

$$ rcases(x & <= a,; y & = b) quad => z $$

$$ rcases(p; q) $$

$$ f = aligned(a & = x; b & = y) $$

$$ g = aligned(x & = f(1.25, y); & <= z; & = w) $$
"#,
    );
    assert!(tex.contains(r"\newtagform{lecture}"), "{tex}");
    assert!(
        tex.contains(
            r"\left.\begin{aligned}
    x & \leq a, \\
    y & = b
  \end{aligned}\right\} \quad \Rightarrow z"
        ),
        "{tex}"
    );
    assert!(
        tex.contains(
            r"\left.\begin{array}{l}
    {p} \\
    {q}
  \end{array}\right\}"
        ),
        "{tex}"
    );
    assert!(
        tex.contains(
            r"f = \begin{aligned}
    a & = x \\
    b & = y
  \end{aligned}"
        ),
        "{tex}"
    );
    assert!(
        tex.contains(
            r"g = \begin{aligned}
    x & = f(1.25, y) \\
    & \leq z \\
    & = w
  \end{aligned}"
        ),
        "{tex}"
    );
}

#[test]
fn vertical_emphasis_is_balanced_in_each_tikz_node() {
    let tex = render_latex(
        r#"use std::mark::sketch::{*, sketch, vertical_at, tcy}
use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

jsarticle(manuscript::get())
...

\sketch(canvas=(5, 12)){

\vertical_at((2, 1))[\strong[年\tcy[2026]\emph[月]]日]

}
"#,
    );
    for cell in [r"\textbf{年}", r"\textbf{2026}", r"\textbf{\emph{月}}"] {
        assert!(tex.contains(cell), "{tex}");
    }
    assert!(!tex.contains(r"\textbf{日}"), "{tex}");
}

#[test]
fn paired_arrows_export_as_single_editable_tikz_paths() {
    let tex = render_latex(
        r#"use std::mark::sketch::{*, sketch, segment, pin}
use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

jsarticle(manuscript::get())
...

\sketch{

\segment(tips="both", (0, 1), (2, 1))

\segment(tips="measure", (0, 0), (2, 0))

\pin((1, 1.5))[$ A_1 $]

}
"#,
    );
    assert!(tex.contains(",<->]"), "{tex}");
    assert!(tex.contains(",|<->|]"), "{tex}");
    assert!(tex.contains("A_{1}"), "{tex}");
}

#[test]
fn a_nested_theorem_flushes_the_outer_heading_before_the_next_anchor() {
    let tex = render_latex(
        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*
my example = newtheorem("Example", "shared", "section")
my claim = newtheorem("Claim", "shared", "section")
jsarticle(manuscript::get())
...

\subsection_title(numbered=true)[Models\hfill()Notes]

\example(title="Outer"):
    \claim:
        Inner.

\example:
    Separate.
"#,
    );
    assert!(tex.contains(r"\begin{example}[Outer]\leavevmode"), "{tex}");
    assert_eq!(tex.matches(r"\leavevmode").count(), 1, "{tex}");
    assert!(
        tex.contains(r"Models\texorpdfstring{\hfill{}}{ }Notes"),
        "{tex}"
    );
}

#[test]
fn a_theorem_mark_can_be_the_only_japanese_character_in_an_article() {
    let src = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

my local_style = theorem_style(mark="．", "local")
my lemma = local_style("Lemma", "lemma", "section")
xearticle(size=10, english=true, manuscript::get())
...

\lemma:
    First.
"#;
    let tex = render_latex(src);
    assert!(tex.contains("program = xelatex"), "{tex}");
    assert!(tex.contains(r"\usepackage{xeCJK}"), "{tex}");
    assert!(!tex.contains(r"\renewcommand{\figurename}"), "{tex}");
    let plain = render_latex(&src.replace('．', "."));
    assert!(plain.contains("program = xelatex"), "{plain}");
    assert!(plain.contains(r"\usepackage{fontspec}"), "{plain}");
    assert!(!plain.contains("xeCJK"), "{plain}");
    let article = render_latex(&src.replace('．', ".").replace("xearticle(", "article("));
    assert!(article.contains("program = pdflatex"), "{article}");
    assert!(!article.contains("fontspec"), "{article}");
}

#[test]
fn named_theorem_styles_do_not_own_counters_or_flatten_proof_titles() {
    let tex = render_latex(
        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

my jp = theorem_style(above=0.8, below=0.5, "jp")
my lemma = jp("補題", "lemma", "section")
my example = jp("例", "lemma", "section")
my remark = newtheorem(style="remark", "注意", "lemma", "section")
my proof = bold_proof "証明"
jsarticle(manuscript::get())
...

# 計算

\lemma(ref="one",title="名前"){One.}

\proof(title="別証"){Alternative.}

\remark{Another.}

\example{\theorem_note[仮定 $x$] Two.}

\proof{Proof body.}
"#,
    );
    for part in [
        r"\newtheoremstyle{jp}{0.8em}{0.5em}{\normalfont}{}{\bfseries}{．}{0.5em}{}",
        r"\theoremstyle{jp}",
        r"\theoremstyle{remark}",
        r"\newtheorem{lemma}{補題}[section]",
        r"\newtheorem{example}[lemma]{例}",
        r"\newtheorem{remark}[lemma]{注意}",
        r"\begin{lemma}[名前]\label{one}",
        r"\begin{example}[仮定",
        r"\renewcommand{\proofname}{\textbf{証明}}",
        r"\begin{proof}[別証]",
    ] {
        assert!(tex.contains(part), "missing {part} in {tex}");
    }
    assert_eq!(tex.matches(r"\newtheoremstyle").count(), 1, "{tex}");
    assert_eq!(tex.matches(r"\begin{proof}").count(), 2, "{tex}");
    assert!(!tex.contains(r"\begin{proof}[証明]"), "{tex}");
}

#[test]
fn a_counter_alias_keeps_the_reference_type_and_the_shared_number() {
    let source = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::ams::article::*
use std::mark::print::*

my theorem = newtheorem("Theorem", "thm", "section")
my definition = newtheorem(style="definition", alias="definition", "Definition", "thm", "section")
amsart(manuscript::get())
...

\ref_name("definition", "concept", plural="concepts")

# Intervals

By \Cref:interval; and \Cref:result;.

\definition(ref="interval"):
    \theorem_note[Bound $ x+y $]Choose an interval.

\theorem(ref="result"):
    The result follows.
"#;
    for yu in [
        source.to_string(),
        source
            .replace("ams::article", "js")
            .replace("amsart(", "jsarticle("),
    ] {
        let tex = render_latex(&yu);
        for part in [
            r"\usepackage{aliascnt}",
            r"\crefname{definition}{concept}{concepts}",
            r"\newtheorem{theorem}{Theorem}[section]",
            r"\newaliascnt{definition}{theorem}",
            r"\newtheorem{definition}[definition]{Definition}",
            r"\aliascntresetthe{definition}",
            r"\begin{definition}[Bound $",
            r"\end{definition}",
        ] {
            assert!(tex.contains(part), "missing {part}\n{tex}");
        }
        assert!(!tex.contains("thm@"), "{tex}");
    }
}

#[test]
fn japanese_theorem_styles_share_a_counter_and_write_native_environments() {
    let tex = render_latex(
        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

my lemma = newtheorem("補題", "thm", "section")
my definition = newtheorem(style="definition","定義","thm","section")
my remark = newtheorem(style="remark","注意","thm","section")
jsarticle(manuscript::get())
...

# 準備

\lemma(ref="first"){One.}

\definition{Two.}

\remark{Three.}
"#,
    );
    assert!(tex.contains(r"\theoremstyle{definition}"), "{tex}");
    assert!(tex.contains(r"\theoremstyle{remark}"), "{tex}");
    assert!(tex.contains(r"\begin{lemma}\label{first}"), "{tex}");
    assert_eq!(tex.matches("[lemma]").count(), 2, "{tex}");
}

#[test]
fn article_titles_use_class_defaults_and_keep_author_colors() {
    let tex = render_latex(
        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::article::*
use std::mark::print::*
my accent = textcolor(22, 54, 82)
write_article manuscript::get()

...

\title: Plain with \accent[ink]

# Observations

The default title color is also an explicit choice here.
"#,
    );
    assert!(
        tex.contains(r"\title{Plain with \textcolor[RGB]{22,54,82}{ink}}"),
        "{tex}"
    );
    assert!(tex.contains(r"\section{Observations}"), "{tex}");
    assert_eq!(tex.matches(r"\textcolor").count(), 1);
}

#[test]
fn ams_section_color_includes_the_number_and_stops_before_the_next_heading() {
    let tex = render_latex(
        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::ams::theorem::*
use std::mark::ams::article::*
use std::mark::print::*
amsart(manuscript::get())

...

\proof:
    The two cases agree.

\textcolor(255,0,0):
    #:bounds Bounds

    Within the group.

    See \citation("book") and \citations[\bibref("book"), \bibref("note")].

# Conclusion

Outside the group.

\reference_list(widest="2", "References"):
    \bibitem("book", "1") Book.

    \bibitem("note", "2") Note.
"#,
    );
    assert!(
        tex.contains(
            r"{\color[RGB]{255,0,0}\section{Bounds}\label{bounds}

  Within the group.

  See \cite{book} and \cite{book,note}.

}"
        ),
        "{tex}"
    );
    assert_eq!(tex.matches("[RGB]").count(), 1, "{tex}");
    assert!(
        tex.contains("\\section{Conclusion}\n\nOutside the group."),
        "{tex}"
    );
}

#[test]
fn ams_section_color_does_not_spread_into_a_partially_colored_paragraph() {
    let tex = render_latex(
        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::print::*
my red = textcolor(255, 0, 0)
amsart(manuscript::get())

...

\red:
    # Title

\red[Marked] and ordinary text.

\red:
    # Next

Plain paragraph.
"#,
    );
    assert!(
        tex.contains(r"{\color[RGB]{255,0,0}\section{Title}}"),
        "{tex}"
    );
    assert!(
        tex.contains(r"\textcolor[RGB]{255,0,0}{Marked} and ordinary text."),
        "{tex}"
    );
    assert!(
        tex.contains(r"{\color[RGB]{255,0,0}\section{Next}}"),
        "{tex}"
    );
}

#[test]
fn ams_credits_keep_colored_runs_and_line_spacing_without_a_paragraph_break() {
    let tex = render_latex(
        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::print::*
my red = textcolor(255, 0, 0)
my blue = textcolor(0, 0, 255)
amsart(manuscript::get())

...

\title: Notes on intervals

\thanks:
    \red[North hall\newline()Old contact]\linebreak(unit="ex", 0.4)\blue[South hall\newline()New contact].

Main statement.\linebreak(2.0)Next statement.\linebreak(-1.0)Last line.

\small[First\linebreak(unit="em", 1.0)Second]
"#,
    );
    assert_eq!(tex.matches(r"\thanks{").count(), 1);
    for part in [
        r"\usepackage{xcolor}",
        r"\textcolor[RGB]{255,0,0}{North hall}",
        r"\textcolor[RGB]{0,0,255}{South hall}",
        r"\\[0.4ex]",
        r"Main statement.\\[2pt]",
        r"Next statement.\\[-1pt]",
        r"{\small First\\[1em]",
    ] {
        assert!(tex.contains(part), "missing {part}\n{tex}");
    }
    assert!(tex.find("New contact").unwrap() < tex.find(r"\maketitle").unwrap());
}

#[test]
fn ams_named_sizes_survive_markup_and_formulas() {
    let tex = render_latex(
        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::ams::theorem::*
use std::mark::ams::article::*
use std::mark::print::*

amsart(size=11, manuscript::get())
...

\small[Smaller \code("WiWi") and $ x $.]

\Large[Larger \small[inside] end.] Normal again.

\Huge[Final]
"#,
    );
    for part in [
        r"{\small Smaller \texttt{WiWi} and $",
        r"{\Large Larger ",
        r"{\small inside}",
        r"{\Large{} end.} Normal again.",
        r"{\Huge Final}",
    ] {
        assert!(tex.contains(part), "missing {part}\n{tex}");
    }
}

#[test]
fn an_explicit_contents_entry_does_not_number_the_heading() {
    let body = r#"
\contents(depth=2)()

\section_title(toc=true, ref="preface")[Preface]

\section_title[Aside]

# Introduction

\subsection_title(toc=true)[A map $ f $]

\subsection_title(numbered=true)[Next]
"#;
    for (imports, class) in [
        ("use std::mark::js::*", "jsarticle"),
        (
            "use std::mark::ams::theorem::*\nuse std::mark::ams::article::*",
            "amsart",
        ),
    ] {
        let yu = format!(
            "use std::mark::format::*\nuse std::mark::typeset::*\nuse std::mark::*\n{imports}\nuse std::mark::print::*\n\n{class}(manuscript::get())\n...\n{body}"
        );
        let tex = render_latex(&yu);
        for fragment in [
            r"\section*{Preface}\label{preface}",
            r"\addcontentsline{toc}{section}{Preface}",
            r"\section*{Aside}",
            r"\section{Introduction}",
            r"\subsection*{A map \texorpdfstring{$ f $}{f}}",
            r"\addcontentsline{toc}{subsection}{A map \texorpdfstring{$ f $}{f}}",
            r"\subsection{Next}",
        ] {
            assert!(tex.contains(fragment), "missing {fragment}\n{tex}");
        }
        assert_eq!(tex.matches(r"\addcontentsline{").count(), 2, "{tex}");
        assert_eq!(tex.matches(r"\label{preface}").count(), 1, "{tex}");
        assert!(!tex.contains("@contents/"));
    }
}

#[test]
fn book_keeps_numbered_parts_before_chapters_and_dates_out_of_authors() {
    let yu = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

jsbook(manuscript::get())
...

\frontmatter()

\title: 幾何学

\subtitle: 空間と距離

\date: 研究集会

\date: 四月

\contents(depth=1)()

\mainmatter()

\part_title(numbered=true, ref="first")[準備]

\chapter_title(numbered=true)[定義]

\part_title(numbered=true)[応用]

第\number_ref:first;部。
"#;
    let tex = render_latex(yu);
    let mut rest = tex.as_str();
    for fragment in [
        r"\frontmatter",
        r"\title{幾何学\\\large 空間と距離}",
        r"\author{}",
        r"\date{研究集会\\四月}",
        r"\maketitle",
        r"\tableofcontents",
        r"\mainmatter",
        r"\part{準備}\label{first}",
        r"\chapter{定義}",
        r"\part{応用}",
        r"\ref{first}",
    ] {
        rest = rest
            .split_once(fragment)
            .unwrap_or_else(|| panic!("{fragment}\n{tex}"))
            .1;
    }
    assert!(!tex.contains("@contents/"));
    let grouped = render_latex(&yu.replace(
        r"\subtitle: 空間と距離",
        "\\subtitle(grouped=true):\n    空間と距離",
    ));
    assert!(
        grouped.contains(r"\title{幾何学\\{\large 空間と距離}}"),
        "{grouped}"
    );
    let lines = render_latex(&yu.replace(
        r"\subtitle: 空間と距離",
        r#"\subtitle(grouped=true):
    \normalsize[本文と同じ]

\subtitle:
    \small[講義]

\front_line("subtitle 10 17"):
    \author: \normalsize[旧版]"#,
    ));
    assert!(
        lines
            .contains(r"\title{幾何学\\{\normalsize 本文と同じ}\\\small 講義\\{\normalsize 旧版}}"),
        "{lines}"
    );
}

#[test]
fn contents_titles_can_differ_from_the_printed_part_and_section() {
    let yu = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

jsarticle(manuscript::get())
...

\contents(depth=2)()

\part_title(toc=true)[Overview]

\section_title(toc_title="Maps and spaces")[Maps between $ X $ and $ Y $]

\subsection_title(toc_title="A & B")[First comparison]

# Introduction
"#;
    let tex = render_latex(yu);
    for fragment in [
        r"\part*{Overview}",
        r"\addcontentsline{toc}{part}{Overview}",
        r"\section*{Maps between \texorpdfstring{$ X $}{X} and \texorpdfstring{$ Y $}{Y}}",
        r"\addcontentsline{toc}{section}{Maps and spaces}",
        r"\subsection*{First comparison}",
        r"\addcontentsline{toc}{subsection}{A \& B}",
        r"\section{Introduction}",
    ] {
        assert!(tex.contains(fragment), "missing {fragment}\n{tex}");
    }
    assert_eq!(tex.matches(r"\addcontentsline{").count(), 3, "{tex}");
    assert!(!tex.contains("@contents/"));
}

#[test]
fn contents_depth_is_native_and_does_not_add_labels_to_the_export() {
    let yu = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::ams::theorem::*
use std::mark::ams::article::*
use std::mark::print::*

amsart(manuscript::get())
...

\contents(depth=2)()

# Intro

##:here Statement

\subsection_title(numbered=true)[A map $ f $]

### Example
"#;
    let tex = render_latex(yu);
    assert!(tex.contains(r"\setcounter{tocdepth}{2}"), "{tex}");
    assert_eq!(tex.matches(r"\tableofcontents").count(), 1, "{tex}");
    assert_eq!(tex.matches(r"\label{").count(), 1, "{tex}");
    assert!(!tex.contains("@contents/"));
    let tex = render_latex(&yu.replace("(depth=2)", ""));
    assert!(!tex.contains("tocdepth"), "{tex}");
    assert!(!tex.contains("contentsname"), "{tex}");
    let tex = render_latex(&yu.replace("(depth=2)", r#"(name="Maps & spaces")"#));
    assert!(!tex.contains("tocdepth"), "{tex}");
    assert!(
        tex.contains(
            r"\begingroup
\renewcommand{\contentsname}{Maps \& spaces}
\tableofcontents
\endgroup"
        ),
        "{tex}"
    );
    assert!(!tex.contains(r"\renewcommand{\figurename}"), "{tex}");
}

#[test]
fn grouped_ams_list_keeps_math_and_later_paragraphs_in_their_item() {
    let tex = render_latex(
        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::ams::theorem::*
use std::mark::ams::article::*
use std::mark::print::*

amsart(manuscript::get())
...

\enumerate(label="(i)"){

1. First item

2. Assume

$$ x=y $$

and finish the argument.

3. Last item

}
"#,
    );
    assert_eq!(tex.matches(r"\begin{enumerate}").count(), 1, "{tex}");
    assert_eq!(tex.matches(r"\item ").count(), 3, "{tex}");
    assert!(tex.contains(r"\usepackage{enumitem}"), "{tex}");
    assert!(
        tex.contains(r"\begin{enumerate}[label=\textup{(\roman*)}]"),
        "{tex}"
    );
    assert!(tex.find(r"\begin{equation*}").unwrap() < tex.find(r"\item Last").unwrap());
    assert!(!tex.contains(r"\setcounter{enumi}"));
}

#[test]
fn explicit_item_labels_survive_plain_and_grouped_lists() {
    let tex = render_latex(
        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::ams::article::*
use std::mark::print::*

amsart(manuscript::get())
...

- \term[\strong[Q.]] Question
- \term[A.] Answer
- Ordinary

\enumerate(start=4):
    1. First

    - \term[$ F_i $] Other

    - \term[] Empty

    2. Next
"#,
    );
    for line in [
        r"\item[\textbf{Q.}] Question",
        r"\item[A.] Answer",
        r"\item Ordinary",
        r"\item First",
        r"\item[$ F_{i} $] Other",
        r"\item[] Empty",
        r"\item Next",
    ] {
        assert!(tex.lines().any(|l| l.trim() == line), "{line}\n{tex}");
    }
}

#[test]
fn short_braces_in_named_sets_preserve_operator_spacing_on_export() {
    let d = draft(
        r"\newcommand{\set}[1]{\left\{#1\right\}}
\section{Test}
$\max\set{a,b}x+\max\{a,b\}x+\left\{x\middle|x>0\right\}$",
    );
    let yu = d["source"].as_str().unwrap();
    assert!(yu.contains(r"lr(brace.l \arg; brace.r)"), "{yu}");
    assert!(yu.contains("fixed(brace.l a,b brace.r)"), "{yu}");
    let tex = render_latex(yu);
    assert_eq!(tex.matches(r"\left\{").count(), 2, "{tex}");
    assert_eq!(tex.matches(r"\right\}").count(), 2, "{tex}");
    assert_eq!(tex.matches(r"\middle|").count(), 1, "{tex}");
    assert!(tex.contains(r"\max \{a, b\}"), "{tex}");
}

#[test]
fn ordinary_sets_with_scripted_limits_can_still_wrap_in_inline_math() {
    let d = draft(
        r"\newcommand{\A}{\mathcal{A}}
\section{Test}
Compare $\{x\in\A\mid \inf_{i\in I} a_i<x\}$ with
$\left\{x\in\A\mid \inf_{i\in I} a_i<x\right\}$.",
    );
    let yu = d["source"].as_str().unwrap();
    assert_eq!(yu.matches("fixed(brace.l").count(), 1, "{yu}");
    assert_eq!(yu.matches("lr(brace.l").count(), 1, "{yu}");
    let tex = render_latex(yu);
    assert_eq!(tex.matches(r"\left\{").count(), 1, "{tex}");
    assert_eq!(tex.matches(r"\right\}").count(), 1, "{tex}");
    assert_eq!(tex.matches(r"\inf_").count(), 2, "{tex}");
}

#[test]
fn native_accents_survive_ams_import_without_overset_rows() {
    let d = draft(
        r"\section{Test}
$\check V_i+\acute x+\grave y+\breve z+\mathring{B}$
$\dot p+\ddot x+\dddot y+\ddddot z+a\cdot (x+y)$",
    );
    let yu = d["source"].as_str().unwrap();
    for value in [
        "check(V)_i",
        "acute(x)",
        "grave(y)",
        "breve(z)",
        "ring(B)",
        "dot(p)",
        "ddot(x)",
        "dddot(y)",
        "ddddot(z)",
    ] {
        assert!(yu.contains(value), "{value}: {yu}");
    }
    let tex = render_latex(yu);
    for cmd in [
        r"\check{V}",
        r"\acute{x}",
        r"\grave{y}",
        r"\breve{z}",
        r"\mathring{B}",
        r"\dot{p}",
        r"\ddot{x}",
        r"\dddot{y}",
        r"\ddddot{z}",
        r"\cdot",
    ] {
        assert!(tex.contains(cmd), "{cmd}: {tex}");
    }
    assert!(!tex.contains(r"\overset{"));
}

#[test]
fn quoted_single_script_macros_share_a_nucleus_and_explicit_groups_do_not() {
    let tex = render_latex(
        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

my pb = '$partial_b$
my up = '$x^j$
my sum_pair = '$x+y_b$

jsarticle(manuscript::get())
...

$ \pb;^j + \up;_b + \sum_pair;^j + (x_b)^j + \pb;_i $
"#,
    );
    for part in [
        r"\partial_{b}^{j}",
        r"x_{b}^{j}",
        r"{x + y_{b}}^{j}",
        r"(x_{b})^{j}",
        r"{\partial_{b}}_{i}",
    ] {
        assert!(tex.contains(part), "{part}: {tex}");
    }
}

#[test]
fn tall_accents_do_not_resize_plain_tex_norms_and_parentheses() {
    let d = draft(
        r"\section{Test}
$\lVert(z-\widehat R_n)^{-1}\rVert$ and $\left\lVert\widetilde R\right\rVert$.",
    );
    let yu = d["source"].as_str().unwrap();
    assert!(yu.contains("fixed(|| (z-widehat(R)_n)^(-1) ||)"), "{yu}");
    assert!(yu.contains("lr(|| widetilde(R) ||)"), "{yu}");
    let tex = render_latex(yu);
    assert!(
        tex.contains(r"\lVert(z - {\widehat{R}}_{n})^{- 1}\rVert"),
        "{tex}"
    );
    assert!(tex.contains(r"\left\|\widetilde{R}\right\|"), "{tex}");
}

#[test]
fn scalable_powers_keep_their_delimiters_across_both_exports() {
    let d = draft(
        r"\section{Test}
\[
O_p\!\left(n^{-1/2}h^{-d/2-1}\right)=O_p\!\left((nh^{d+2})^{-1/2}\right).
\]
Compare $(n^{-1/2}h^{-d/2-1})$ and $f(x^2+y^2)$.",
    );
    let yu = d["source"].as_str().unwrap();
    assert!(yu.contains("fixed((n^("), "{yu}");
    let tex = render_latex(yu);
    assert_eq!(tex.matches(r"\left(").count(), 2, "{tex}");
    assert!(
        tex.contains(r"\left(n^{- 1 / 2} h^{- d / 2 - 1}\right)"),
        "{tex}"
    );
    assert!(
        tex.contains(r"\left((n h^{d + 2})^{- 1 / 2}\right)"),
        "{tex}"
    );
    assert!(tex.contains(r"(n^{- 1 / 2} h^{- d / 2 - 1})"), "{tex}");
    assert!(tex.contains(r"f(x^{2} + y^{2})"), "{tex}");
}

#[test]
fn plain_parentheses_survive_a_scalable_set_macro_in_an_inverse_image() {
    let tex = r"\newcommand{\set}[1]{\left\{#1\right\}}
\section{Test}
\[\mu(\set{i})=\mu(p^{-1}(\set{i}))\]
Compare $\mu\left(\set{i}\right)$ and $f(i)$.";
    let d = draft(tex);
    let yu = d["source"].as_str().unwrap();
    assert!(
        yu.contains(r"my set arg = '$lr(brace.l \arg; brace.r)$"),
        "{yu}"
    );
    let formula = &d["map"]["math"]["formulas"][0];
    assert_eq!(
        part(yu, formula, "yu_").matches("fixed((").count(),
        3,
        "{yu}"
    );
    let uses = formula["uses"].as_array().unwrap();
    assert_eq!(uses.len(), 2);
    for site in uses {
        assert_eq!(part(tex, site, ""), r"\set");
        assert_eq!(part(yu, site, "yu_"), "set");
    }
    let output = render_latex(yu);
    assert_eq!(output.matches(r"\left(").count(), 1, "{output}");
    assert_eq!(output.matches(r"\left\{").count(), 3, "{output}");
    assert!(
        output
            .replace(' ', "")
            .contains(r"(p^{-1}(\left\{i\right\}))"),
        "{output}"
    );
    assert!(output.contains("f(i)"), "{output}");
}

#[test]
fn ordinary_fence_size_and_scripts_survive_article_export() {
    let tex = render_latex(
        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

jsarticle(manuscript::get())
...

$$ fixed((x/y))^2 + fixed([frac(x,y)]) + fixed(|| x/y ||) + fixed(| x/y |) + fixed(brace.l x/y brace.r) + (x/y) $$
"#,
    );
    for expected in [
        r"(\frac{x}{y})^{2}",
        r"[\frac{x}{y}]",
        r"\lVert\frac{x}{y}\rVert",
        r"\lvert\frac{x}{y}\rvert",
        r"\{\frac{x}{y}\}",
        r"\left(",
    ] {
        assert!(tex.contains(expected), "{expected} in {tex}");
    }
}

#[test]
fn final_conjunction_exports_with_cleverefs_last_name() {
    let tex = render_latex(
        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

jsarticle(manuscript::get())
...

\ref_style(pair="および", middle="、", final="、および", range="から")

#:sec_a 甲

\cref("sec_a, sec_b, sec_c")を参照。

#:sec_b 乙

#:sec_c 丙
"#,
    );
    for expected in [
        r"\newcommand{\crefpairconjunction}{および}",
        r"\newcommand{\crefmiddleconjunction}{、}",
        r"\newcommand{\creflastconjunction}{、および}",
        r"\newcommand{\crefrangeconjunction}{から}",
        r"\cref{sec_a,sec_b,sec_c}",
    ] {
        assert!(tex.contains(expected), "{expected} in {tex}");
    }
    assert!(!tex.contains(r"\creffinalconjunction"));
}

#[test]
fn js_list_dimensions_are_em_values_not_fixed_coordinates() {
    let tex = render_latex(
        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

jsarticle(manuscript::get())
...

\enumerate(label="(a)", margin=2, spacing=0.25, around=0.4){

1. はじめ。

$$ x = y $$

2. 続き。

}
"#,
    );
    assert_eq!(tex.matches(r"\begin{enumerate}").count(), 1, "{tex}");
    assert!(tex.contains(r"label=\textup{(\alph*)}"), "{tex}");
    assert!(
        tex.contains("leftmargin=2em,topsep=0.4em,itemsep=0.25em"),
        "{tex}"
    );
    assert_eq!(tex.matches(r"\item ").count(), 2, "{tex}");
}

#[test]
fn paragraph_search_options_round_trip_only_the_overrides_in_each_class() {
    let settings = "pretolerance=-1, tolerance=900, line_penalty=20, hyphen_penalty=10000,
        explicit_hyphen_penalty=-5, relation_penalty=0, binary_penalty=1000,
        adjacent_demerits=4000, double_hyphen_demerits=20000, final_hyphen_demerits=-10, ";
    let prefix = "use std::mark::format::*\nuse std::mark::typeset::*\n";
    for (imports, writer) in [
        (
            "use std::mark::ams::article::*",
            "amsart(lmodern=true, microtype=true, ",
        ),
        ("use std::mark::article::*", "article(layout=\"tex\", "),
        (
            "use std::mark::*\nuse std::mark::js::*\nuse std::mark::print::*",
            "jsarticle(",
        ),
        (
            "use std::mark::*\nuse std::mark::js::*\nuse std::mark::print::*",
            "ltjsarticle(",
        ),
    ] {
        let output = |opts: &str| {
            render_latex(&format!(
                "{prefix}{imports}\n{writer}{opts}manuscript::get())\n...\n\nOne paragraph.\n"
            ))
        };
        let custom = output(settings);
        let plain = output("");
        assert_eq!(output("overfull=\"reflow\", "), plain);
        assert_eq!(
            output("display_breaks=\"tex\", hyphen_patterns=\"ams\", "),
            plain
        );
        assert_eq!(
            output("display_breaks=\"yumark\", hyphen_patterns=\"tex\", "),
            plain
        );
        assert_eq!(output(&format!("overfull=\"tex\", {settings}")), custom);
        if matches!(writer.split('(').next(), Some("amsart" | "article")) {
            let local = "balance=line_balance(line=0, hyphen=800, consecutive=100000000), ";
            assert_eq!(output(local), plain);
            assert_eq!(output(&format!("{local}{settings}")), custom);
        }
        assert!(!custom.contains("linecosts="));
        for cmd in [
            r"\pretolerance=-1",
            r"\tolerance=900",
            r"\linepenalty=20",
            r"\hyphenpenalty=10000",
            r"\exhyphenpenalty=-5",
            r"\relpenalty=0",
            r"\binoppenalty=1000",
            r"\adjdemerits=4000",
            r"\doublehyphendemerits=20000",
            r"\finalhyphendemerits=-10",
        ] {
            assert_eq!(
                custom.lines().filter(|&line| line == cmd).count(),
                1,
                "{writer}: {cmd} in {custom}"
            );
            assert!(
                !plain
                    .lines()
                    .any(|l| l.starts_with(cmd.split_once('=').unwrap().0)),
                "{plain}"
            );
        }
    }
}

#[test]
fn document_break_settings_export_as_ordinary_class_parameters() {
    let ams = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
amsart(size=11, layout="yumark", line_breaks="tex", leading=16.25, indent=0,
    ragged_bottom=true, emergency_stretch=1.5, hyphen_pages=true, manuscript::get())
...

# Test

Sample paragraph.
"#;
    let tex = render_latex(ams);
    for field in [
        r"\documentclass[11pt]{amsart}",
        r"\linespread{1.25}",
        r"\setlength{\normalparindent}{0pt}",
        r"\setlength{\parindent}{\normalparindent}",
        r"\raggedbottom",
        r"\setlength{\emergencystretch}{1.5em}",
        r"\brokenpenalty=0",
        r"\section{Test}",
    ] {
        assert!(tex.contains(field), "missing {field} in {tex}");
    }
    assert!(!tex.contains("line_breaks"));
    let soft = render_latex(&ams.replace("hyphen_pages=true", "broken_penalty=250"));
    assert!(soft.contains(r"\brokenpenalty=250"), "{soft}");
    let simple = render_latex(&format!(
        "{}amsart(manuscript::get())\n...\n\nBody.\n",
        ams.split("amsart(").next().unwrap()
    ));
    for default in [
        "brokenpenalty",
        "emergencystretch",
        "normalparindent",
        "linespread",
        "raggedbottom",
    ] {
        assert!(!simple.contains(default), "{simple}");
    }
    let article = render_latex(
        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::article::*
article(layout="tex", page_breaks="yumark", indent=16, manuscript::get())
...
Body.
"#,
    );
    assert!(
        article.contains(r"\setlength{\parindent}{16bp}"),
        "{article}"
    );
    assert!(article.contains(r"\brokenpenalty=10000"), "{article}");
}

#[test]
fn ams_export_preserves_structure_and_current_text() {
    let yu = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::ams::theorem::*
use std::mark::ams::article::*
use std::mark::print::*

my thm = newtheorem("Theorem", "thm", "section")
my lem = newtheorem("Lemma", "thm", "section")
my ex = newtheorem(style="definition", "Example", "thm", "section")
my rem = newtheorem(style="remark", "Remark", "rem", "unnumbered")
amsart(paper="a4", size=11, tags="right", equations="section", manuscript::get())
...

\title(short="Notes"){Intervals 1--5}

\author(short="AA"){An Author}

\email{aa@example.org}

\keywords{Classification}

\abstract{A summary.

$$ x=y $$

After the equation.}

#:intro Background--examples

\section_title[Special case $ x = 1 $]

\subsection_title(numbered=true, ref="detail")[A refinement]

\lem(ref="base", title="Base case"){First.}

\thm(ref="main"){\theorem_note[Case $ x = 2 $]The edited statement.}

\proof{First use \number_ref:base;.

$$ x=y $$

Now we are done.}

\ex{Example body.}

\rem{A remark.}
"#;
    let tex = render_latex(yu);
    assert!(!tex.contains("{lmodern}"), "{tex}");
    let accented = render_latex(&yu.replace("First.", "Café."));
    assert!(accented.contains("Café."), "{accented}");
    assert!(
        !accented.contains("{fontenc}") && !accented.contains("{lmodern}"),
        "{accented}"
    );
    let extended = render_latex(
        &yu.replace("Intervals", "«Þing»")
            .replace("First.", "Sąsiedztwo."),
    );
    for piece in [
        r"\RequirePackage{textcase}",
        r"\usepackage[T1,OT1]{fontenc}",
        r"\DeclareTextAccentDefault{\k}{T1}",
        r"\DeclareTextSymbolDefault{\TH}{T1}",
        r"\DeclareTextSymbolDefault{\guillemetleft}{T1}",
        r"\DeclareTextSymbolDefault{\guillemetright}{T1}",
    ] {
        assert!(extended.contains(piece), "{extended}");
    }
    assert!(!extended.contains("{lmodern}"), "{extended}");
    let modern = render_latex(
        &yu.replace("amsart(", "amsart(lmodern=true, ")
            .replace("First.", "Café ą."),
    );
    assert!(modern.contains(r"\usepackage[T1]{fontenc}"), "{modern}");
    assert_eq!(modern.matches(r"\usepackage{lmodern}").count(), 1);
    assert!(!modern.contains("DeclareTextAccentDefault"), "{modern}");
    for piece in [
        r"\documentclass[11pt,a4paper,reqno]{amsart}",
        r"\numberwithin{equation}{section}",
        r"\title[Notes]{Intervals 1--5}",
        r"\author[AA]{An Author}",
        r"\email{aa@example.org}",
        r"\keywords{Classification}",
        r"\section{Background--examples}\label{intro}",
        r"\section*{Special case \texorpdfstring{$ x = 1 $}{x=1}}",
        r"\subsection{A refinement}\label{detail}",
        r"\newtheorem{theorem}{Theorem}[section]",
        r"\newtheorem{lemma}[theorem]{Lemma}",
        r"\theoremstyle{definition}",
        r"\newtheorem{example}[theorem]{Example}",
        r"\theoremstyle{remark}",
        r"\newtheorem*{remark}{Remark}",
        r"\begin{lemma}[Base case]\label{base}",
        r"\begin{theorem}[Case $ x = 2 $]\label{main}",
        r"The edited statement.",
        r"\end{theorem}",
        r"\ref{base}",
    ] {
        assert!(tex.contains(piece), "missing {piece}\n{tex}");
    }
    for absent in [
        r"\renewcommand{\section}",
        r"\yuHead",
        "yuStatement",
        r"\square",
        "Proof.",
    ] {
        assert!(!tex.contains(absent), "unexpected {absent}\n{tex}");
    }
    let mut body = tex.as_str();
    for piece in [
        r"\begin{abstract}",
        r"\begin{equation*}",
        "After the equation.",
        r"\end{abstract}",
        r"\maketitle",
        r"\begin{proof}",
        r"\begin{equation*}",
        "Now we are done.",
        r"\end{proof}",
        r"\begin{example}",
    ] {
        body = body
            .split_once(piece)
            .unwrap_or_else(|| panic!("missing {piece}\n{tex}"))
            .1;
    }
}

#[test]
fn optional_proof_title_preserves_references_and_the_position_of_the_end_mark() {
    let yu = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::ams::theorem::*
use std::mark::ams::article::*
use std::mark::print::*

amsart(manuscript::get())

...

# Notes

\lemma(ref="identity"){An equality.}

\proof{\proof_heading[Proof of Lemma \number_ref:identity; for $x = 0$.] Use

$$ x^2 = 0 $$

\qed_here()

}

\proof(title="Second proof"){An interval 3--5 and `--keep`.}
"#;
    let tex = render_latex(yu);
    assert_eq!(tex.matches(r"\begin{proof}").count(), 2, "{tex}");
    assert_eq!(tex.matches(r"\end{proof}").count(), 2);
    assert!(
        tex.contains(r"\begin{proof}[Proof of Lemma \ref{identity} for $ x = 0 $]"),
        "{tex}"
    );
    assert!(tex.contains(r"\begin{proof}[Second proof]"));
    assert!(tex.contains(r"\texttt{-{}-keep}"), "{tex}");
    assert!(
        tex.contains(
            "  \\begin{equation*}\n    x^{2} = 0\\qedhere\n  \\end{equation*}\n\\end{proof}"
        ),
        "{tex}"
    );
    assert_eq!(tex.matches(r"\qedhere").count(), 1);
}

#[test]
fn picture_slide_emits_an_editable_label_clipped_image_and_detached_note() {
    let source = r#"use std::mark::beamer::theme::*
use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::beamer::*
use std::mark::print::*

beamer(size=10,classic=true,manuscript::get())

...

\frame(plain=true)[]{

\rect_at(0, 0, 160, 90, ink(250,250,250))

\text_box(align="center", bold=true, 5, 10, 40, 3.5, ink(0,30,90))[Panel A--B]

\image_at(trim=crop(0.1,0.2,0.1,0), 10, 20, 40, 30, "panel.png")

\speaker_notes{Outside the page.}

}
"#;
    let tex = render_latex(source);
    for part in [
        r"\begin{frame}[plain]",
        r"\SlideText{14.173}{28.346}",
        "Panel A–B",
        "panel.png",
        r"\clipbox",
        r"\note{",
        "Outside the page.",
        r"\end{frame}",
    ] {
        assert!(tex.contains(part), "missing {part}\n{tex}");
    }
    assert_eq!(tex.matches("Outside the page.").count(), 1);
    assert!(!tex.contains(r"\yuStart"));
    let changed = render_latex(&source.replace("Panel A--B", "Revised label"));
    assert!(changed.contains("Revised label") && !changed.contains("Panel A–B"));
    assert!(tex.contains("width=100bp,height=100bp"));
    let crop = source.replace("0.1,0.2,0.1,0", "0.333333,0.125,0,0.02");
    let sized = render_latex_media(&crop, Some(r#"{"panel.png":[603,808]}"#));
    assert!(sized.contains("width=603bp,height=808bp"), "{sized}");
    assert!(sized.contains(r"\clipbox{201.0000bp 16.1600bp 0.0000bp 101.0000bp}"));
    for bad in [
        r#"{"panel.png":[9999,0]}"#,
        r#"{"other.png":[120,240]}"#,
        "{",
    ] {
        assert_eq!(render_latex_media(source, Some(bad)), tex);
    }
}

#[test]
fn subequation_group_preserves_forward_references_row_labels_and_macro_offsets() {
    let tex = r"\newcommand{\RR}{\mathbb{R}}
\section{Test}
\[a\overset{\eqref{eq:all}}{=}b\underset{\eqref{eq:b}}{=}c\]
\begin{subequations}\label{eq:all}
\begin{align}
  x &= \RR\label{eq:a}\\
  \label{eq:b}y &= \eqref{eq:a}
\end{align}
\end{subequations}
\begin{equation}c=3\label{eq:more}\end{equation}
$\ref{eq:more}$";
    let result = draft(tex);
    let source = result["source"].as_str().unwrap();
    let group = &result["map"]["math"]["formulas"][1];
    assert_eq!(group["kind"], "subequations", "{result}");
    let rows = part(source, group, "yu_");
    assert!(rows.starts_with("$$::eq_all\n    "), "{source}");
    assert!(rows.contains("\\label(\"eq_a\") \\\n    "), "{rows}");
    assert!(rows.ends_with("\\label(\"eq_b\")\n$$"), "{rows}");
    assert!(
        source.contains(r#"\eqnum("eq_b")"#) && source.contains(r#"\refnum("eq_more")"#),
        "{source}"
    );
    let item = &result["map"]["items"][group["item"].as_u64().unwrap() as usize];
    assert_eq!(
        item["equations"][1],
        json!({"label":"eq:b","target":"eq_b","row":1})
    );
    let latex = render_latex(source);
    for key in ["eq_all", "eq_a", "eq_b", "eq_more"] {
        assert_eq!(
            latex.matches(&format!(r"\label{{{key}}}")).count(),
            1,
            "{latex}"
        );
    }
    for block in [
        r"\begin{subequations}",
        r"\end{subequations}",
        r"\begin{align}",
        r"\eqref{eq_b}",
    ] {
        assert!(latex.contains(block), "{latex}");
    }
}

#[test]
fn unnamed_branches_keep_unlabelled_rows_and_failed_branches_withdraw_their_labels() {
    let tex = r"\section{Test}
\begin{subequations}
\begin{equation}a=1\end{equation}
\begin{equation}\label{eq:b}b=2\end{equation}
\end{subequations}
\begin{equation}\label{eq:later}x=\ref{eq:b}\end{equation}";
    let good = draft(tex);
    let source = good["source"].as_str().unwrap();
    assert!(
        source.contains("$$::\n    a=1 \\\n    b=2 \\label(\"eq_b\")\n$$"),
        "{source}"
    );
    assert!(render_latex(source).contains(r"\begin{subequations}"));
    for bad in [r"\unknown", r"\ref{missing}", r"\notag", r"\label{eq:b}"] {
        let result = draft(&tex.replace("a=1", &format!("a=1{bad}")));
        assert!(
            result["map"]["math"]["formulas"][0]["reason"].is_string(),
            "{result}"
        );
        assert!(
            result["map"]["math"]["formulas"][1]["reason"].is_string(),
            "{result}"
        );
        assert!(!result["source"].as_str().unwrap().contains(r"\refnum("));
    }
}

#[test]
fn draft_resolves_forward_and_cyclic_references_without_inserting_numbers() {
    let tex = r"\section{Test}\label{sec:head}
\[a\overset{\eqref{eq:later}}{=}b\]
\begin{equation}\label{eq:one}
A\xrightarrow{\text{See \ref{sec:head}, \eqref{eq:later}}}B
\end{equation}
\begin{equation}\label{eq:later}
\begin{aligned}
b&\underset{\eqref{eq:one}}{=}a\\
x&=y
\end{aligned}
\end{equation}
As in $f_{\ref{eq:one}} + \text{see \ref*{eq:later}} + \ref*{sec:head}$.";
    let d = draft(tex);
    let yu = d["source"].as_str().unwrap();
    let f = d["map"]["math"]["formulas"].as_array().unwrap();
    assert_eq!(f.len(), 4, "{yu}");
    assert!(f.iter().all(|v| v["reason"].is_null()), "{yu} {f:?}");
    assert_eq!(yu.matches(r#"\eqnum("eq_later")"#).count(), 2, "{yu}");
    assert!(yu.contains(r#"\refnum(text=true, "sec_head")"#), "{yu}");
    assert!(yu.contains(r#"\eqnum("eq_one")"#), "{yu}");
    assert!(
        yu.contains(r#"\refnum_plain(text=true, "eq_later")"#),
        "{yu}"
    );
    assert!(yu.contains(r#"\refnum_plain("sec_head")"#), "{yu}");
    let latex = render_latex(yu);
    for link in [
        r"\text{\ref*{eq_later}}",
        r"\ref*{sec_head}",
        r"\ref{sec_head}",
        r"\ref{eq_one}",
        r"\eqref{eq_later}",
        r"\eqref{eq_one}",
    ] {
        assert!(latex.contains(link), "{link} in {latex}");
    }
}

#[test]
fn a_literal_equation_withdraws_all_dependent_math_handles() {
    for bad in [r"\unknown", r"\ref{missing}"] {
        let input = r"\section{Test}
\begin{equation}\label{a}a+\ref{b}\end{equation}
\begin{equation}\label{b}b+\ref{c}\end{equation}
\begin{equation}\label{c}BAD\end{equation}
\begin{equation}\label{d}d=0\end{equation}
\[x\overset{\eqref{a}}{=}z\]
\[y\overset{\eqref{d}}{=}z\]"
            .replace("BAD", bad);
        let d = draft(&input);
        let yu = d["source"].as_str().unwrap();
        let f = d["map"]["math"]["formulas"].as_array().unwrap();
        assert_eq!(
            f.iter().filter(|v| v["reason"].is_string()).count(),
            4,
            "{yu}"
        );
        assert!(!yu.contains(r"\refnum("));
        assert_eq!(yu.matches(r"\eqnum(").count(), 1);
        assert!(yu.contains(r#"\eqnum("eq_d")"#));
        render_latex(yu);
    }
}

#[test]
fn math_notes_keep_each_number_as_a_reference_even_before_its_label() {
    let source = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*
use std::mark::ams::math::{*, overset}

jsarticle(equations="document", manuscript::get())
...

#:intro First

$$ a overset(\eqnum("later"),=) b $$

$$ A xrightarrow(\refnum("intro") ", " \eqnum("later")) B $$

$$:later
x = y
$$
"#;
    for s in [
        source.to_string(),
        source.replace("$$:later", "$$ a = b \\numbered $$\n\n$$:later"),
    ] {
        let tex = render_latex(&s);
        assert_eq!(tex.matches(r"\eqref{later}").count(), 2, "{tex}");
        assert_eq!(tex.matches(r"\ref{intro}").count(), 1, "{tex}");
        assert_eq!(tex.matches(r"\label{later}").count(), 1, "{tex}");
        assert!(!tex.contains("data-ref") && !tex.contains('\0'));
    }
}

#[test]
fn custom_math_tags_roundtrip_as_structured_references() {
    let tex = render_latex(
        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::print::*
use std::mark::ams::article::*
amsart(manuscript::get())
...

See $ \eqnum("star") $, $ \eqnum("bi") $ and \paren_ref:bi;.

$$ x = 0 \label("star") \tag("∗") $$

$$ y = 1 \label("bi") \tag("BI₁₂") $$

$$ x = y \label("text") \tag_plain("A-*") $$

See $ \refnum("text") $.
"#,
    );
    for fragment in [
        r"\tag{$*$}\label{star}",
        r"\tag{BI$_{12}$}\label{bi}",
        r"\tag*{A-*}\label{text}",
        r"\eqref{star}",
        r"\ref{text}",
    ] {
        assert!(tex.contains(fragment), "{fragment}\n{tex}");
    }
    assert_eq!(tex.matches(r"\eqref{bi}").count(), 2, "{tex}");
}

#[test]
fn jsarticle_document_equations_keep_a_live_counter_and_grouped_alignment() {
    let tex = render_latex(
        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

jsarticle(equations="document", manuscript::get())
...

#:one First

$$:first
a &= b \ &= c
$$

#:two Second

$$:second
x = y
$$
"#,
    );
    for part in [
        r"\begin{equation}",
        r"\begin{aligned}",
        r"\label{first}",
        r"\label{second}",
    ] {
        assert!(tex.contains(part), "missing {part} in {tex}");
    }
    for part in [r"\numberwithin{equation}", r"\tag{", r"\begin{align}"] {
        assert!(!tex.contains(part), "found {part} in {tex}");
    }
}

#[test]
fn substack_in_a_sum_roundtrips_without_an_ordinary_array() {
    let yu = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

jsarticle(manuscript::get())
...

$ sum_(substack(i in I; j in J)) a_(i,j) $
"#;
    let tex = render_latex(yu);
    for part in [r"\sum", r"\substack{", r"\in", r"\\"] {
        assert!(tex.contains(part), "missing {part} in {tex}");
    }
    assert!(!tex.contains(r"\begin{array}"), "{tex}");
}

#[test]
fn jsclasses_export_the_native_title_geometry_and_display_glue() {
    let yu = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

my lemma = newtheorem("補題", "common", "section")
my proof = newproof "証明"
jsarticle(size=11, magnify=false, fixed=true, margin=20, display_spacing=(7, 2, 1), manuscript::get())
...

\title: 表題

\author: 著者

\date: 2026年

#:intro 和文

\lemma(ref="one"){主張。}

\proof{証明の中身。}
"#;
    let tex = render_latex(yu);
    for part in [
        r"% !TeX program = uplatex",
        r"\documentclass[uplatex,dvipdfmx,nomag*,11pt,a4paper]{jsarticle}",
        r"\usepackage[margin=20mm]{geometry}",
        r"\setlength{\abovedisplayskip}{7pt plus 2pt minus 1pt}",
        r"\setlength{\belowdisplayskip}{7pt plus 2pt minus 1pt}",
        r"\title{表題}",
        r"\author{著者}",
        r"\date{2026年}",
        r"\maketitle",
        r"\section{和文}\label{intro}",
        r"\newtheorem{lemma}{補題}[section]",
        r"\begin{proof}",
        r"\end{proof}",
    ] {
        assert!(tex.contains(part), "missing {part} in {tex}");
    }
    for part in [
        r"\renewcommand{\section}",
        r"\renewcommand{\LARGE}",
        r"\fontsize",
        r"\yuDisplayPitch",
        r"\CJKecglue",
        r"\usepackage{xeCJK}",
        r"\emergencystretch",
    ] {
        assert!(!tex.contains(part), "unexpected {part} in {tex}");
    }
    assert!(tex.contains(r"\brokenpenalty=10000"), "{tex}");
    let custom = render_latex(&yu.replace(
        "size=11",
        "size=11, emergency_stretch=1.5, broken_penalty=250",
    ));
    assert!(custom.contains(r"\brokenpenalty=250"), "{custom}");
    assert!(
        custom.contains(r"\setlength{\emergencystretch}{1.5em}"),
        "{custom}"
    );
    let lua = yu.replace(
        "jsarticle(size=11, magnify=false, fixed=true",
        "ltjsarticle(size=11",
    );
    assert!(render_latex(&lua).contains(r"\emergencystretch=3em"));
    assert!(
        render_latex(&lua.replace("size=11", "size=11, hyphen_pages=true"))
            .contains(r"\brokenpenalty=0")
    );
    let zero = render_latex(&lua.replace("size=11", "size=11, emergency_stretch=0"));
    assert!(
        zero.contains(r"\setlength{\emergencystretch}{0em}"),
        "{zero}"
    );
}

#[test]
fn article_keeps_run_in_titles_and_anonymous_document_counters() {
    let yu = r#"use std::mark::ams::math::{*, align}
use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::article::*
use std::mark::print::*

article(equations="document", manuscript::get())
...

# First

\paragraph_title(toc_title="Short")[Bound] This is a bound.

$$
    x=13 \numbered
$$

# Next

\subparagraph_title(numbered=false)[Step] The next step.

$$
    y=14 \numbered
$$
"#;
    let tex = render_latex(yu);
    for key in [
        "\\paragraph[Short]{Bound}\nThis is a bound.",
        "\\subparagraph*{Step}\nThe next step.",
    ] {
        assert!(tex.contains(key), "missing {key} in {tex}");
    }
    assert_eq!(tex.matches(r"\begin{equation}").count(), 2, "{tex}");
    for key in [
        r"\numberwithin{equation}",
        r"\tag{",
        r"\setcounter{secnumdepth}",
    ] {
        assert!(!tex.contains(key), "unexpected {key} in {tex}");
    }
}

#[test]
fn run_in_titles_and_an_empty_proof_title_keep_their_structure() {
    let yu = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

my proof = newproof "証明"
jsarticle(manuscript::get())
...

\paragraph_title[補足 $x$] ここから本文。

\subparagraph_title(numbered=false)[追記]もう一段落。

\proof:
    \proof_title[\chars(".")]短い説明。
"#;
    let tex = render_latex(yu);
    for key in [
        r"\paragraph{補足 \texorpdfstring{$ x $}{x}}",
        r"\subparagraph*{追記}",
        r"\begin{proof}[]",
    ] {
        assert!(tex.contains(key), "missing {key} in {tex}");
    }
    assert!(!tex.contains(r"\blacksquare"));
}

#[test]
fn jsbook_preserves_class_defaults_without_manual_layout() {
    let yu = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

jsbook(size=11, opening=2, manuscript::get())
...

本文
"#;
    let tex = render_latex(yu);
    assert!(
        tex.contains(r"\documentclass[uplatex,dvipdfmx,11pt,a4paper,openleft,papersize]{jsbook}")
            && tex.contains(r"\usepackage[hidelinks,setpagesize=false]{hyperref}"),
        "{tex}"
    );
    for part in [
        r"{geometry}",
        r"\@makechapterhead",
        r"\renewcommand{\chapter",
        r"\yuChapterNumber",
        r"\emergencystretch",
    ] {
        assert!(!tex.contains(part), "{tex}");
    }
}

#[test]
fn article_with_styled_headings_proof_and_listing_exports_semantic_latex() {
    let yu = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*
my lemma = newtheorem("Lemma", "common", "section")
my proof = newproof "Proof"
ltjsarticle(size=11, margin=23, manuscript::get())
...

\section_title[Identity $ x=1 $]

\subsection_title(numbered=true, ref="detail")[The \strong[example]]

\lemma(ref="one", title="Value"){This is the claim.}

\proof{\proof_title[Derivation.]We have

$$ A xmapsto(y,i) B $$

}

\graphic(width=60,"sample.png")

\figcaption(ref="fig"){A figure.}

```listing python first=12
price = "$7", "\example{}"
```
"#;
    let tex = render_latex(yu);
    for piece in [
        r"% !TeX program = lualatex",
        r"\documentclass[11pt,a4paper]{ltjsarticle}",
        r"\usepackage[margin=23mm]{geometry}",
        r"\section*{Identity \texorpdfstring{$ x = 1 $}{x=1}}",
        r"\subsection{The \textbf{example}}\label{detail}",
        r"\newtheorem{lemma}{Lemma}[section]",
        r"\begin{lemma}[Value]\label{one}",
        r"\end{lemma}",
        r"\begin{proof}[Derivation]",
        r"\end{proof}",
        r"\xmapsto[{i}]{y}",
        r"\includegraphics[width=0.6\linewidth,keepaspectratio]{sample.png}",
        r"\captionof{figure}{A figure.}\label{fig}",
        r"\begin{lstlisting}[language=Python,numbers=left,firstnumber=12]",
        r#"price = "$7", "\example{}""#,
        r"\end{lstlisting}",
    ] {
        assert!(tex.contains(piece), "missing {piece} in {tex}");
    }
}

#[test]
fn macro_calls_do_not_shadow_native_delimiters_or_matrices() {
    let tex = r"\newcommand{\abs}[1]{d(#1)}
\newcommand{\vmat}[1]{b(#1)}
\newcommand{\absFn}[1]{x(#1)}
\section{Test}
$\left|\abs{p}\right|+\absFn{z}+\vmat{x}$";
    let d = draft(tex);
    let yu = d["source"].as_str().unwrap();
    assert!(yu.contains("lr(| absFn(p) |)+absFnFn(z)+vmatFn(x)"), "{yu}");
    let u = d["map"]["math"]["formulas"][0]["uses"].as_array().unwrap();
    assert_eq!(u.len(), 3);
    assert_eq!(part(yu, &u[0], "yu_"), "absFn");
}

#[test]
fn fixed_absolute_aliases_and_norms_preserve_their_delimiters_and_nested_sites() {
    let tex = r"\newcommand{\abs}[1]{\lvert#1\rvert}
\newcommand{\norm}[1]{\lVert#1\rVert}
\newcommand{\R}{\mathbb{R}}
\section{Test}
\[\abs{x}+\abs{\prod_{i=1}^n \R}+\norm{\frac12}\]";
    let d = draft(tex);
    let yu = d["source"].as_str().unwrap();
    assert!(yu.contains(r"my norm arg = '$fixed(|| \arg; ||)$"), "{yu}");
    assert!(
        yu.contains("abs(x)+fixed(| product_(i=1)^n bb(R) |)+norm(frac(1,2))"),
        "{yu}"
    );
    let sites = d["map"]["math"]["formulas"][0]["uses"].as_array().unwrap();
    assert_eq!(
        sites.iter().map(|u| part(yu, u, "yu_")).collect::<Vec<_>>(),
        ["abs", "fixed", "bb(R)", "norm"]
    );
    assert_eq!(sites[0]["native"], sites[1]["native"]);
    assert_eq!(part(tex, &sites[1], ""), r"\abs");
    assert_eq!(part(tex, &sites[2], ""), r"\R");
    let returned = render_latex(yu);
    assert!(
        returned.contains(r"\lvert\prod") && returned.contains(r"\lVert\frac"),
        "{returned}"
    );

    let auto = draft(
        r"\newcommand{\abs}[1]{\left|#1\right|}
\section{Test}
\[\abs{\frac12}\]",
    );
    let source = auto["source"].as_str().unwrap();
    assert!(source.contains("lr(| frac(1,2) |)"), "{source}");
    assert!(render_latex(source).contains(r"\left|"));
    let nested = draft(
        r"\newcommand{\abs}[1]{\left|#1\right|}
\newcommand{\R}{\mathbb{R}}
\section{Test}
$\sup\abs{\R}+\abs{x}^2$",
    );
    let yu = nested["source"].as_str().unwrap();
    let uses = nested["map"]["math"]["formulas"][0]["uses"]
        .as_array()
        .unwrap();
    assert_eq!(
        uses.iter().map(|u| part(yu, u, "yu_")).collect::<Vec<_>>(),
        ["lr", "bb(R)", "lr"]
    );
    assert!(render_latex(yu).contains(r"\left|x\right|^{2}"), "{yu}");
}

#[test]
fn native_aliases_and_literal_fences_share_spelling_but_keep_distinct_origins() {
    let tex = r"\newcommand{\abs}[1]{\lvert#1\rvert}
\newcommand{\mag}[1]{\left|#1\right|}
\section{Test}
$\left|\abs{p}\right|+\mag{q}$";
    let d = draft(tex);
    let yu = d["source"].as_str().unwrap();
    assert!(
        yu.contains("lr(| abs(p) |)+mag(q)") && !yu.contains("my abs") && yu.contains("my mag"),
        "{yu}"
    );
    let u = d["map"]["math"]["formulas"][0]["uses"].as_array().unwrap();
    assert_eq!(u.len(), 2);
    assert_eq!(part(yu, &u[0], "yu_"), "abs");
    assert_eq!(u[0]["yu_start"], yu.find("abs(p)").unwrap());
    assert_eq!(u[0]["native"], json!([0, tex.find('\n').unwrap()]));
    assert_eq!(part(tex, &u[1], ""), r"\mag");
    for replacement in [json!([]), json!([u[1], u[0]])] {
        let mut map = d["map"].clone();
        let m = &mut map["math"];
        m["formulas"][0]["uses"] = replacement;
        m.as_object_mut().unwrap().remove("revision");
        m.sort_all_objects();
        m["revision"] = json!(format!("{:x}", Sha256::digest(m.to_string().as_bytes())));
        assert!(verify(&map, tex, yu).is_err());
    }
}

#[test]
fn statement_title_precedes_a_display_when_there_is_no_opening_paragraph() {
    let yu = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*
my lemma = newtheorem("Lemma", "shared", "document")
jsarticle(manuscript::get())
...

\lemma(ref="test", title="Identity"){

$$ a=b $$

}
"#;
    let tex = render_latex(yu);
    assert!(tex.contains("Identity") && tex.contains("a = b"), "{tex}");
}

#[test]
fn floating_captions_use_their_environment_and_original_placement() {
    let source = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::ams::article::*
use std::mark::print::*
amsart(manuscript::get())
...

\figure_block(place="!htbp"):
    A picture.

    \figcaption(ref="point"):
        Point set.

\table_block(place="t", centered=false, wide=true):
    \tablecaption(ref="sample"):
        Data.

    Entries.
"#;
    let tex = render_latex(source);
    for part in [
        "\\begin{figure}[!htbp]\n  \\centering\n",
        "  A picture.\n  \\caption{Point set.}\\label{point}\n\\end{figure}",
        r"\end{figure}",
        "\\begin{table*}[t]\n",
        r"  \caption{Data.}\label{sample}",
        "  Entries.\n\\end{table*}",
    ] {
        assert!(tex.contains(part), "missing {part} in {tex}");
    }
    assert_eq!(tex.matches(r"\centering").count(), 1, "{tex}");
    for part in [
        r"\captionof{",
        r"\usepackage{float}",
        r"\usepackage{capt-of}",
    ] {
        assert!(!tex.contains(part), "unexpected {part} in {tex}");
    }
}

#[test]
fn starred_captions_keep_their_place_without_stepping_the_float_counter() {
    for (module, writer) in [("ams::article", "amsart"), ("js", "jsarticle")] {
        let source = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::MODULE::*
use std::mark::print::*
WRITER(manuscript::get())
...

\link_to("setup")[See the setup] on page \page_ref:setup;.

\subsubsection_title(ref="setup")[Setup]

\figure_block:
    A picture.

    \figcaption(numbered=false):
        A \strong[plain] note.

    \figcaption(ref="actual"):
        Data.

\table_block:
    \tablecaption(numbered=false):
        Values.

    Entries.

\figcaption(numbered=false):
    Standalone.
"#
        .replace("MODULE", module)
        .replace("WRITER", writer);
        let tex = render_latex(&source);
        for expected in [
            r"\usepackage{caption}",
            r"\hyperref[setup]{See the setup}",
            r"\pageref{setup}",
            r"\subsubsection*{Setup}\label{setup}",
            r"  \caption*{A \textbf{plain} note.}",
            r"  \caption{Data.}\label{actual}",
            r"  \caption*{Values.}",
            r"\captionof*{figure}{Standalone.}",
        ] {
            assert!(tex.contains(expected), "missing {expected} in {tex}");
        }
        assert_eq!(tex.matches(r"\caption{").count(), 1, "{tex}");
        assert!(!tex.contains(r"\usepackage{capt-of}"), "{tex}");
    }
}

#[test]
fn floating_japanese_figures_keep_fixed_placement_and_ordinary_captions() {
    let tex = render_latex(
        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*
jsarticle(manuscript::get())
...

\figure_block(place="H"):
    甲乙。

    \figcaption(ref="fig"):
        図版。

\table_block:
    \tablecaption(ref="t"):
        表題。

    甲乙。

\figcaption(ref="outside"):
    図外。
"#,
    );
    for part in [
        r"\usepackage{float}",
        r"\usepackage{capt-of}",
        "\\begin{figure}[H]\n  \\centering\n",
        "  甲乙。\n  \\caption{図版。}\\label{fig}\n\\end{figure}",
        "\\begin{table}\n  \\centering\n",
        r"  \caption{表題。}\label{t}",
        r"\captionof{figure}{図外。}\label{outside}",
    ] {
        assert!(tex.contains(part), "missing {part} in {tex}");
    }
    assert!(
        tex.find(r"\usepackage{float}").unwrap()
            < tex.find(r"\usepackage[hidelinks]{hyperref}").unwrap()
    );
    assert_eq!(tex.matches(r"\captionof{").count(), 1, "{tex}");
}

#[test]
fn floating_article_tables_keep_cells_rules_and_column_types() {
    let source = r#"use std::mark::tabular::{*, table, row, cells, cell, shortstack}
use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::ams::article::*
use std::mark::print::*
amsart(manuscript::get())
...

\table_block(place="htbp"):
    \table(size=9, padding=3)[l:22%,c,r]:
        \row(above="top")[Input & Source & Locator]

        \row(above="mid", below="bottom")[Data & $ x $ & Chapter]

    \tablecaption(ref="tab"):
        Sources.
"#;
    let plain = source
        .replace("std::mark::ams::article", "std::mark::article")
        .replace("amsart(manuscript", "article(manuscript");
    for text in [source, &plain] {
        let tex = render_latex(text);
        for part in [
            r"\begin{table}[htbp]",
            r"\begin{tabular}{",
            r"\toprule",
            if text == source {
                r"Input & Source & Locator"
            } else {
                r"{Input} & {Source} & {Locator}"
            },
            r"\midrule",
            r"\bottomrule",
            r"\end{tabular}",
            r"\caption{Sources.}\label{tab}",
            r"\end{table}",
        ] {
            assert!(tex.contains(part), "missing {part} in {tex}");
        }
        assert_eq!(tex.matches(r"\begin{table}").count(), 1, "{tex}");
    }
}
