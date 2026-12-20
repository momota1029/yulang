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
    assert!(yu.contains(r"my texmmetric arg = '$d^(\arg;)_(\texmR;)$"));
    let m = &d["map"]["math"];
    let defs = m["definitions"].as_array().unwrap();
    assert_eq!(
        defs.iter()
            .map(|v| v["name"].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["R", "metric", "supp"]
    );
    assert_eq!(defs[1]["arity"], 1);
    assert_eq!(
        part(&tex, &defs[1], ""),
        r"\newcommand{\metric}[1]{d^{#1}_{\R}}"
    );
    assert_eq!(defs[1]["uses"][0]["name"], "R");
    assert!(!yu.contains("texmunused"));
    let f = m["formulas"].as_array().unwrap();
    assert_eq!(f.len(), 7);
    for x in &f[..2] {
        assert_eq!(part(&tex, x, ""), r"$\metric{x}$");
        assert_eq!(part(yu, x, "yu_"), "$ texmmetric(x) $");
        assert_eq!(x["uses"][0]["name"], "metric");
    }
    assert_eq!(f[2]["reason"], r"unsupported command: \unknown");
    assert!(part(yu, &f[2], "yu_").starts_with(r"\tex_literal("));
    for x in &f[3..5] {
        assert!(x.get("reason").is_none());
        assert_eq!(part(&tex, x, ""), "$x$");
        assert_eq!(part(yu, x, "yu_"), "$ x $");
    }
    assert_eq!(f[5]["kind"], "equation");
    assert_eq!(f[6]["kind"], "equation");
    assert_eq!(f[5]["item"], 2);
    assert!(part(yu, &f[6], "yu_").starts_with("$$:texref4"));
    assert!(yu.contains(r"\ref:texref4;"));
    for entry in defs.iter().chain(f) {
        for u in entry["uses"].as_array().unwrap() {
            let name = u["name"].as_str().unwrap();
            assert_eq!(part(&tex, u, ""), format!("\\{name}"));
            assert_eq!(part(yu, u, "yu_"), format!("texm{name}"));
        }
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
    assert!(yu.contains("\\bib(\"abc\")（p.\u{a0}113）"));
    assert!(yu.contains("\\bib(\"xyz\")（(補足\u{a0}$ \\texmR; $)）"));
    let formulas = d["map"]["math"]["formulas"].as_array().unwrap();
    assert_eq!(formulas.len(), 2);
    assert_eq!(part(tex, &formulas[0], ""), r"$\frac12$");
    assert_eq!(part(yu, &formulas[0], "yu_"), "$ frac(1,2) $");
    assert_eq!(part(tex, &formulas[1], ""), r"\(\R\)");
    assert_eq!(part(yu, &formulas[1], "yu_"), r"$ \texmR; $");
    let u = &formulas[1]["uses"][0];
    assert_eq!(part(tex, u, ""), r"\R");
    assert_eq!(part(yu, u, "yu_"), "texmR");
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
    assert!(yu.contains(r#"\bib("abc")（\tex_literal("\\unknown{$x$ and $x$}")）"#));
    assert!(yu.contains(r#"\bib("abc")（\tex_literal("$\\unused$ and $\\unknown$")）"#));
    assert!(yu.contains(r#"\bib("abc")（\tex_literal("$$x$$")）"#));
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
        "unsupported environment: array",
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
    assert!(!d["source"].as_str().unwrap().contains(r"\ref:"));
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
        ("/definitions/0/arity", json!(1)),
        ("/definitions/1/uses", json!([])),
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
    assert!(yu.contains(r"\remark:texref2{"), "{yu}");
    assert!(yu.contains(r"\ref:texref2;"));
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
    assert_eq!(yu.matches(r"\tex_fit(9)").count(), 2, "{yu}");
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
    assert!(yu.contains("my texmA = '$(dfrac(1,2))$"));
    let items = &d["map"]["items"];
    assert_eq!(items[1]["review"], json!(["automatic delimiter size"]));
    assert_eq!(items[2]["review"], json!(["literal TeX"]));
    assert!(items[3]["review"].is_null());
    let fs = &d["map"]["math"]["formulas"];
    assert_eq!(part(yu, &fs[0], "yu_"), r"$ \texmB;+binom(n,k) $");
    assert_eq!(part(tex, &fs[0]["uses"][0], ""), r"\B");
    assert_eq!(part(yu, &fs[0]["uses"][0], "yu_"), "texmB");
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
    assert_eq!(part(yu, &fs[2], "yu_"), "$ texmdfrac(y) $");
    assert_eq!(fs[3]["reason"], r"unsupported macro: \|");
    assert_eq!(fs[4]["reason"], r"unsupported macro: \,");
}

#[test]
fn explicit_ams_imports_and_escaped_number_sign_render_together() {
    use std::{path::PathBuf, thread};
    use yu_core::yumark::latex;
    let d = draft(
        r"\section{Test}
$\dfrac12+\binom nk+\|x\|+\# A$",
    );
    let yu = d["source"].as_str().unwrap();
    assert!(yu.contains(r##"$ dfrac(1,2)+binom(n,k)+lr(|| x ||)+"#"A $"##));
    let main = PathBuf::from("main.yu");
    let files = [(main.clone(), yu.into())].into();
    let text = thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(move || latex(&main, &files))
        .unwrap()
        .join()
        .unwrap()
        .unwrap_or_else(|e| panic!("{e}\n{yu}"));
    assert!(text.contains(r"\#"), "{text}");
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
    assert_eq!(part(yu, &fs[2], "yu_"), "$ texmgrouped(x y) $");
    assert_eq!(part(yu, &fs[3], "yu_"), "$ texmhatarg(x) $");
    assert_eq!(part(yu, &fs[4], "yu_"), "$ texmhatarg(α) $");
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
    assert_eq!(part(yu, &m["formulas"][1], "yu_"), r"$ \texmdownarrow; $");
    assert_eq!(
        part(tex, &m["definitions"][0], ""),
        r"\renewcommand{\downarrow}{z}"
    );
}
