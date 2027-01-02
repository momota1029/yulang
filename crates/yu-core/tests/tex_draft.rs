#![cfg(all(feature = "pdf", feature = "syntax", not(target_family = "wasm")))]

use std::{path::PathBuf, thread};
use yu_core::yumark::{latex, tex_map::Request};

fn request(tex: &str, section: Option<usize>) -> Request {
    Request {
        source: tex.to_owned(),
        section,
        path: None,
        draft_path: None,
    }
}

#[test]
fn prose_dashes_do_not_change_map_offsets_or_inline_math() {
    let tex = r"\section{A--B}
頁 12--34. X---Y. A-B. $a-b$. \textendash{} and \textemdash{}.";
    let draft = request(tex, Some(0)).convert().unwrap();
    let yu = draft["source"].as_str().unwrap();
    assert!(yu.contains("A–B"), "{yu}");
    assert!(yu.contains("頁 12–34. X—Y. A-B."), "{yu}");
    assert!(yu.contains("– and —."), "{yu}");
    yu_core::yumark::tex_map::verify(&draft["map"], tex, yu).unwrap();
}

#[test]
fn inline_math_headings_keep_relative_depth_labels_and_exact_spans() {
    let tex = r"\documentclass{amsart}
\newcommand{\R}{\mathbb{R}}
\newcommand{\V}{\mathbb{R}^2}
\begin{document}
\section{Introduction}
\subsection{A--B on $\V$}
\label{sec:plane}
\subsubsection{区間 \(\R\) and $x^2$}
See \ref{sec:plane}.
\end{document}
"
    .replace('\n', "\r\n");
    let sub = tex.find(r"\subsection").unwrap();
    for (draft, first, next) in [
        (
            request(&tex, None).convert_document().unwrap(),
            "subsection",
            "subsubsection",
        ),
        (
            request(&tex, Some(sub)).convert().unwrap(),
            "section",
            "subsection",
        ),
    ] {
        let yu = draft["source"].as_str().unwrap();
        assert!(
            yu.contains(&format!(
                r#"\{first}_title(numbered=true, ref="sec_plane")[A–B on $ \V; $]"#
            )),
            "{yu}"
        );
        assert!(
            yu.contains(&format!(
                r"\{next}_title(numbered=true)[区間 $ bb(R) $ and $ x^2 $]"
            )),
            "{yu}"
        );
        assert!(!yu.contains(r"\literal("));
        let map = &draft["map"];
        let formulas = map["math"]["formulas"].as_array().unwrap();
        assert_eq!(formulas.len(), 3);
        for (f, raw) in formulas.iter().zip([r"$\V$", r"\(\R\)", "$x^2$"]) {
            let start = f["start"].as_u64().unwrap() as usize;
            let end = f["end"].as_u64().unwrap() as usize;
            assert_eq!(&tex[start..end], raw);
            assert!(f.get("reason").is_none());
        }
        yu_core::yumark::tex_map::verify(map, &tex, yu).unwrap();
        let output = render_latex(yu);
        assert!(output.contains(&format!(r"\{first}{{A")), "{output}");
        assert!(output.contains(&format!(r"\{next}{{区間")), "{output}");
        assert!(output.contains(r"\mathbb{R}"), "{output}");
        assert!(output.contains(r"\label{sec_plane}"), "{output}");
        assert!(output.contains(r"\ref{sec_plane}"), "{output}");
    }
}

#[test]
fn unnumbered_headings_keep_their_structure_and_unknown_titles_fall_back_once() {
    let tex = r"\section*{Preface}
\subsection*{A map $f$}
\section{A $z$ and $\unknown{z}$}
\label{bad}
";
    let draft = request(tex, None).convert_document().unwrap();
    let yu = draft["source"].as_str().unwrap();
    assert!(yu.contains(r"\section_title[Preface]"), "{yu}");
    assert!(yu.contains(r"\subsection_title[A map $ f $]"), "{yu}");
    assert_eq!(yu.matches(r"\literal(").count(), 1, "{yu}");
    assert!(yu.contains("#:sec_bad TeX"), "{yu}");
    let map = &draft["map"];
    let formulas = map["math"]["formulas"].as_array().unwrap();
    assert_eq!(formulas.len(), 3);
    for f in &formulas[1..] {
        assert_eq!(f["reason"], "heading");
    }
    yu_core::yumark::tex_map::verify(map, tex, yu).unwrap();
    let output = render_latex(yu);
    assert!(output.contains(r"\section*{Preface}"), "{output}");
    assert!(output.contains(r"\subsection*{A map "), "{output}");
}

#[test]
fn ranges_round_trip_the_exact_section() {
    let tex = "% \\section{hidden}\r\n\\begin{document}\r\n\\section{導入}\r\n\\label{sec:test}\r\n\r\nab\r\n\\subsection{Details}\r\ncd\r\n\\section{Second}\r\nx\r\n\\end{document}\r\n";
    let list = request(tex, None).convert().unwrap();
    let sections = list["sections"].as_array().unwrap();
    assert_eq!(sections.len(), 3);
    let start = tex.find("\\section{導入}").unwrap();
    let end = tex.find("\\section{Second}").unwrap();
    assert_eq!(sections[0]["start"], start);
    assert_eq!(sections[0]["end"], end);
    assert_eq!(sections[1]["end"], end);
    assert!(request(tex, Some(start + 1)).convert().is_err());
    let draft = request(tex, Some(start)).convert().unwrap();
    assert!(
        yu_core::yumark::tex_map::verify(&draft["map"], tex, draft["source"].as_str().unwrap())
            .is_ok()
    );
    let items = draft["map"]["items"].as_array().unwrap();
    assert_eq!(items[0]["label"], "sec:test");
    assert_eq!(items.len(), 4);
    let mut at = start;
    let yu = draft["source"].as_str().unwrap();
    for item in items {
        assert_eq!(item["start"], at);
        let to = item["end"].as_u64().unwrap() as usize;
        assert_eq!(item["original"], &tex[at..to]);
        let a = item["yu_start"].as_u64().unwrap() as usize;
        let b = item["yu_end"].as_u64().unwrap() as usize;
        assert!(!yu[a..b].trim().is_empty());
        at = to;
    }
    assert_eq!(at, end);
}

#[test]
fn draft_renders_references_and_quotes_unknown_tex() {
    let tex = r#"\section{Introduction}
See \ref{result} and \cite[p. 17]{article}.

\begin{theorem}[A result]
\label{result}
If $x = 1$ then $x^2=1$. Also $\frac{1}{2}=\sqrt{x}$.
\end{theorem}
\begin{proof}
Direct.
\end{proof}
\begin{equation}
\label{identity}
a^2+b^2=c^2
\end{equation}
\input{other.tex}
\unknown{"%{builtin::abort "no"}"}
"#;
    let draft = request(tex, Some(0)).convert().unwrap();
    let yu = draft["source"].as_str().unwrap();
    assert!(yu.contains("\\theorem:thm_result:\n    （A result） If "));
    assert!(yu.contains(r"\ref:thm_result;"));
    assert!(yu.contains("\\proof:\n    Direct.\n\n"));
    assert!(yu.contains("$$:eq_identity"));
    assert!(yu.contains(r#"\bib_at("article", "p. 17")"#));
    assert!(!yu.contains("%{"));
    assert!(yu.contains("frac(1,2)=sqrt(x)"));
    assert!(!yu.contains(r"\embed"));
    let result = render_latex(yu);
    assert!(result.contains("Introduction"));
    assert!(result.contains(r"\ref{thm_result}"), "{result}");
    assert!(result.contains(r"\label{thm_result}"), "{result}");
    assert!(result.contains(r"\cite[p. 17]{article}"), "{result}");
    assert!(result.contains("Direct."), "{result}");
}

fn render_latex(yu: &str) -> String {
    let main = PathBuf::from("main.yu");
    let files = [(main.clone(), yu.into())].into();
    thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(move || latex(&main, &files))
        .unwrap()
        .join()
        .unwrap()
        .unwrap_or_else(|e| panic!("{e}\n{yu}"))
}

#[test]
fn magnified_jsarticle_can_retain_the_drivers_default_paper() {
    let source = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

jsarticle(size=11, manuscript::get())
...

本文
"#;
    let default = render_latex(source);
    assert!(
        default.contains(r"\documentclass[uplatex,dvipdfmx,11pt,a4paper,papersize]{jsarticle}")
            && default.contains(r"\usepackage[hidelinks,setpagesize=false]{hyperref}"),
        "{default}"
    );
    let migrated = render_latex(&source.replace("size=11", "size=11, papersize=false"));
    assert!(
        migrated.contains(r"\documentclass[uplatex,dvipdfmx,11pt,a4paper]{jsarticle}")
            && migrated.contains(r"\usepackage[hidelinks]{hyperref}"),
        "{migrated}"
    );
    assert!(!migrated.contains("setpagesize=") && !migrated.contains(",papersize"));
}

#[test]
fn js_topic_scopes_the_heading_face_to_the_title() {
    let source = r#"use std::mark::lecture::*
use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

my course = lecture_notes(compact=true)
my subheading = topic course
jsarticle(size=11, parindent=0, custom=true, sub_before=7, sub_after=1, manuscript::get())
...

\subheading:
    Taylor 展開

本文
"#;
    let output = render_latex(source);
    assert!(
        output.contains(r"\noindent {\headfont\bfseries \textcolor[RGB]{22,54,82}{\textbf{Taylor 展開}}}\par\nobreak")
            && output.contains("本文"),
        "{output}"
    );
}

#[test]
fn js_claim_keeps_a_live_number_and_a_heading_instead_of_a_theorem_list() {
    let source = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::ams::theorem::*
use std::mark::print::*

jsarticle(size=11, parindent=0, custom=true, sub_before=7, sub_after=1, blueink="225c8f", manuscript::get())
...

\claim(3):
    \lemma(ref="first"):
        交点の個数　\link_to("dest")[証明]\thinspace()\scriptsize[p.\page_number:dest;]

続く段落。\ref:next;と\ref:other;を参照。

\lemma(ref="other"):
    通常の本文。

\claim(7):
    \proposition(ref="next"):
        他の種類の見出し

#:dest 証明

\ref:first;と\number_ref:first;
"#;
    let output = render_latex(source);
    for part in [
        r"\newcounter{lemma}",
        r"\newenvironment{lemma}",
        r"\noindent\headfont\bfseries\color[HTML]{225C8F}",
        r"\refstepcounter{lemma}補題\thelemma\qquad",
        r"\setcounter{lemma}{2}",
        r"\begin{lemma}\label{first}交点の個数\hfill{}",
        r"\newtheorem{lemmaA}{補題}[section]",
        r"\begin{lemmaA}\label{other}",
        r"\hyperref[next]{命題~\ref*{next}\null}",
        r"補題\ref{other}",
        r"\hyperref[first]{補題~\ref*{first}\null}と\ref{first}",
        r"\ref{first}",
        r"\newenvironment{proposition}",
        r"\refstepcounter{lemma}命題\thelemma\qquad",
        r"\setcounter{lemma}{6}",
    ] {
        assert!(output.contains(part), "{part}: {output}");
    }
}

#[test]
fn proof_wraps_do_not_turn_source_indents_into_word_spaces() {
    for end in ["\n", "\r\n"] {
        let tex = concat!(
            "\\begin{document}\n\\section{Result}\n\\begin{proof}\n",
            "  First $x$.  \n\t  Equality holds\n    for $y$.\n",
            "  A  pair~of\\ words. To% editorial\n    gether.\n",
            "\\end{proof}\n\\end{document}"
        )
        .replace('\n', end);
        let draft = request(&tex, None).convert_document().unwrap();
        let yu = draft["source"].as_str().unwrap();
        assert!(
            yu.contains("\\proof:\n    First $ x $. Equality holds for $ y $."),
            "{yu}"
        );
        assert!(yu.contains("A  pair\u{a0}of\u{a0}words. Together."), "{yu}");
        yu_core::yumark::tex_map::verify(&draft["map"], &tex, yu).unwrap();
    }
}

#[test]
fn indented_statements_keep_their_formula_and_macro_ranges() {
    let tex = r"\newcommand{\A}{x}
\begin{document}
\section{Test}
\begin{lemma}[原文]
\label{lem:first}
最初の $\A$。
\begin{equation}
\A=2
\end{equation}
最後の $\A$。
\end{lemma}
\begin{proof}
% No visible text
\end{proof}
\begin{proof}Same line.\end{proof}
Next paragraph.
\end{document}"
        .replace('\n', "\r\n");
    let d = request(&tex, None).convert_document().unwrap();
    let yu = d["source"].as_str().unwrap();
    let expected = r"\lemma:lem_first:
    （原文） 最初の $ \A; $。

    $$
        \A;=2 \numbered
    $$

    最後の $ \A; $。

\proof{}

\proof{
Same line.
}

Next paragraph.";
    assert!(yu.contains(expected), "{yu}");
    let formulas = d["map"]["math"]["formulas"].as_array().unwrap();
    assert_eq!(formulas.len(), 3);
    for f in formulas {
        let usage = &f["uses"][0];
        let start = usage["yu_start"].as_u64().unwrap() as usize;
        let end = usage["yu_end"].as_u64().unwrap() as usize;
        assert_eq!(&yu[start..end], "A");
    }
    yu_core::yumark::tex_map::verify(&d["map"], &tex, yu).unwrap();
}

#[test]
fn document_markers_preserve_the_rest_of_the_line() {
    let tex = "preamble\r\n\\begin{document}本文 % \\end{document}\r\n末尾\\end{document}ignored";
    let range = tex.find("本文").unwrap()..tex.rfind("\\end").unwrap();
    let d = request(tex, Some(range.start)).convert().unwrap();
    assert_eq!(d["map"]["items"][0]["original"], &tex[range]);
    let yu = d["source"].as_str().unwrap();
    assert!(yu.contains("本文") && yu.contains("末尾") && !yu.contains("ignored"));
}

#[test]
fn commented_closers_and_nested_unknown_environments_do_not_split_blocks() {
    let tex = r"\section*{Acknowledgements}
\begin{theorem}
A % \end{theorem}
B
\end{theorem}
\begin{paragraph}
\begin{paragraph}inner\end{paragraph}
outer
\end{paragraph}
";
    let d = request(tex, Some(0)).convert().unwrap();
    let items = d["map"]["items"].as_array().unwrap();
    assert_eq!(items.len(), 3);
    assert_eq!(
        items[0]["review"],
        serde_json::json!(["unnumbered heading"])
    );
    assert!(items[1]["original"].as_str().unwrap().contains("\nB\n"));
    assert!(items[2]["original"].as_str().unwrap().contains("\nouter\n"));
    assert_eq!(items[2]["kind"], "tex");
    assert_eq!(items[2]["review"], serde_json::json!(["literal TeX"]));
    let yu = d["source"].as_str().unwrap();
    assert!(!yu.contains("# Acknowledgements"));
    assert!(yu.contains(r"\\begin{paragraph}"));
}

#[test]
fn grouped_commas_are_atoms_and_malformed_inputs_and_markers_stay_literal() {
    let tex = r"1. Text

$\frac{a,b}{c}$ and $\frac{a,b}$ and $x^^2$ but $\frac{\frac{x}{y}}{z}$.";
    let d = request(tex, Some(0)).convert().unwrap();
    let yu = d["source"].as_str().unwrap();
    assert!(yu.contains(r#"\literal("1. Text")"#));
    // The comma belongs to the numerator. A missing denominator still
    // falls back as a unit and must not consume the next formula.
    assert!(yu.contains("$ frac(a comma b,c) $"), "{yu}");
    assert!(yu.contains(r#"\literal("$\\frac{a,b}$")"#));
    yu_core::yumark::tex_map::verify(&d["map"], tex, yu).unwrap();
    assert!(yu.contains(r#"\literal("$x^^2$")"#));
    assert!(yu.contains("$ frac(frac(x,y),z) $"));
}

#[test]
fn document_resolves_labels_across_sections_and_keeps_the_lead() {
    let tex = concat!(
        "\\newcommand{\\R}{\\mathbb{R}}\r\n",
        "\\begin{document}\r\n",
        "導入 $\\R$ and \\ref{second}.\r\n\r\n",
        "\\section{One}\r\n\\label{first}\r\n",
        "One.\r\n\r\n\\section{Two}\r\n\\label{second}\r\n",
        "See \\ref{first}.\r\n",
        "\\end{document}\r\nignored",
    );
    let result = request(tex, None).convert_document().unwrap();
    let map = &result["map"];
    let yu = result["source"].as_str().unwrap();
    assert_eq!(map["section"]["start"], tex.find("導入").unwrap());
    assert_eq!(map["section"]["end"], tex.find("\\end").unwrap());
    assert!(yu.contains("導入") && !yu.contains("ignored"));
    assert_eq!(map["math"]["definitions"], serde_json::json!([]));
    assert!(yu.contains("$ bb(R) $"));
    assert_eq!(map["math"]["formulas"][0]["uses"][0]["name"], "R");
    for key in ["first", "second"] {
        let items = map["items"].as_array().unwrap();
        let item = items.iter().find(|v| v["label"] == key).unwrap();
        assert_eq!(yu.matches(item["target"].as_str().unwrap()).count(), 2);
    }
    yu_core::yumark::tex_map::verify(map, tex, yu).unwrap();
    assert!(request(tex, Some(0)).convert_document().is_err());
}

#[test]
fn document_keeps_unheaded_fragments_and_does_not_follow_input_files() {
    let tex = "Before.\n\\section{One}\n\\input{outside}\n\\section{Two}\nAfter.\n";
    let result = request(tex, None).convert_document().unwrap();
    let yu = result["source"].as_str().unwrap();
    assert!(yu.contains("Before.") && yu.contains("After.") && yu.contains("outside"));
    assert_eq!(result["map"]["section"]["start"], 0);
    assert_eq!(result["map"]["section"]["end"], tex.len());
    assert!(request("", None).convert_document().is_err());
}

#[test]
fn stars_in_prose_do_not_start_emphasis_or_swallow_the_rest_of_a_draft() {
    let result = request("\\section{A*}\na*b\n\n\\section{B}\nMore.", None)
        .convert_document()
        .unwrap();
    let draft = result["source"].as_str().unwrap();
    assert!(draft.contains(r#"\literal("a*b ")"#) || draft.contains(r#"\literal("a*b")"#));
    assert!(draft.contains("# B"));
    assert!(draft.contains("article(manuscript::get())") && !draft.contains("tex_grid"));
}

#[test]
fn latin_names_in_titles_and_prose_leave_math_and_map_offsets_intact() {
    let tex = r#"\section{\'{S}wiat i G\"odel}
M{\"u}ller, \v{C}ech, Erd\H{o}s, \L{}ukasz, Garc\'{\i}a, Fran\c cais,
\AE{}gir, Dvo\v r\'ak, H\aa kon, \textit{Gro{\ss}e} and $x^2 + y^2$.
"#;
    let result = request(tex, None).convert_document().unwrap();
    let yu = result["source"].as_str().unwrap();
    assert!(yu.contains("# Świat i Gödel"), "{yu}");
    assert!(
        yu.contains("Müller, Čech, Erdős, Łukasz, García, Français,"),
        "{yu}"
    );
    assert!(yu.contains("Ægir, Dvořák, Håkon, Große"), "{yu}");
    assert!(!yu.contains(r"\literal("));
    assert_eq!(
        result["map"]["math"]["formulas"].as_array().unwrap().len(),
        1
    );
    yu_core::yumark::tex_map::verify(&result["map"], tex, yu).unwrap();
}

#[test]
fn text_accents_do_not_evaluate_unknown_arguments_or_shadow_a_command() {
    let tex = r#"\newcommand{\v}[1]{x}
\begin{document}
Try \v{c}, \'{abc}, \'{\other}, \iota and \'東京.
\end{document}"#;
    let result = request(tex, None).convert_document().unwrap();
    let yu = result["source"].as_str().unwrap();
    assert!(!yu.contains('č'));
    for s in [r"\\v{c}", r"\\'{abc}", r"\\'{\\other}", r"\\iota"] {
        assert!(yu.contains(s), "{yu}");
    }
    yu_core::yumark::tex_map::verify(&result["map"], tex, yu).unwrap();
}

#[test]
fn unresolved_references_keep_the_key_and_remain_reviewable() {
    let tex = r#"\section{Start}
See \ref{target}, \pageref{target}, \ref{a-b}(a), \eqref{a-b}, \pageref{終}.

\section{Next}
\label{target}
Body.
"#;
    let result = request(tex, None).convert_document().unwrap();
    let yu = result["source"].as_str().unwrap();
    let map = &result["map"];
    assert!(yu.contains(r"\ref:sec_target;") && yu.contains(r"\page_ref:sec_target;"));
    assert!(yu.contains(r#"\missing("ref","a-b");(a)"#), "{yu}");
    assert!(yu.contains(r#"\missing("eqref","a-b")"#));
    assert!(yu.contains(r#"\missing("pageref","終")"#));
    assert!(!yu.contains(r"\literal("));
    assert_eq!(
        map["unresolved_references"],
        serde_json::json!(["a-b", "終"])
    );
    assert_eq!(
        map["items"][1]["review"],
        serde_json::json!(["unresolved label"])
    );
    yu_core::yumark::tex_map::verify(map, tex, yu).unwrap();
    let unsafe_keys = request(r#"Never \ref{x\input{a}} or \ref{x"y}"#, None)
        .convert_document()
        .unwrap();
    assert!(unsafe_keys["map"].get("unresolved_references").is_none());
    assert!(
        unsafe_keys["source"]
            .as_str()
            .unwrap()
            .contains(r"\literal(")
    );
}

#[test]
fn multiline_locators_and_connectives_remain_editable() {
    let tex = "(a) Statement $p$- and $q$-bounds, with\\ space.\n\nSee \\cite[Theorem~3,\r\np.~$x$]{book}.";
    let d = request(tex, None).convert_document().unwrap();
    let yu = d["source"].as_str().unwrap();
    assert!(yu.contains("Statement $ p $- and $ q $-bounds"), "{yu}");
    assert!(
        yu.contains("\\bib_note(\"book\")[Theorem\u{a0}3, p.\u{a0}$ x $]"),
        "{yu}"
    );
    assert!(yu.contains("with\u{a0}space"));
    assert!(!yu.contains(r"\literal("), "{yu}");
    yu_core::yumark::tex_map::verify(&d["map"], tex, yu).unwrap();
    let output = render_latex(yu);
    assert!(
        output.contains(r"\cite[Theorem~3, p.~$ x $]{book}"),
        "{output}"
    );
}

#[test]
fn frame_options_and_adjacent_labels_link_both_ways() {
    let tex = r"\documentclass{beamer}
\begin{document}
\begin{frame}{First}\label{a}
See \ref{b} on \pageref{b}.
\end{frame}
\begin{frame}[plain,label=b]{Second}
See \ref{a}.
\end{frame}
\end{document}";
    let d = request(tex, None).convert_document().unwrap();
    let yu = d["source"].as_str().unwrap();
    for expected in [
        r#"\slide_label("frm_a")"#,
        r#"\slide_label("frm_b")"#,
        r"\ref:frm_a;",
        r"\ref:frm_b;",
        r"\page_ref:frm_b;",
    ] {
        assert!(yu.contains(expected), "{yu}");
    }
    assert!(!yu.contains(r"\literal("));
    assert!(d["map"].get("unresolved_references").is_none());
    yu_core::yumark::tex_map::verify(&d["map"], tex, yu).unwrap();
    let dup = request(&tex.replace("label=b", "label=a"), None)
        .convert_document()
        .unwrap();
    assert_eq!(
        dup["map"]["unresolved_references"],
        serde_json::json!(["a", "b"])
    );
    assert!(!dup["source"].as_str().unwrap().contains(r"\slide_label("));
}

#[test]
fn unlabelled_slide_equations_advance_without_consuming_a_label() {
    let tex = r"\documentclass{beamer}
\begin{document}
\begin{frame}{Proof}
\begin{equation}a=1\end{equation}
\begin{equation}\label{eq:item}b=2\end{equation}
See \eqref{eq:item}.
\end{frame}
\end{document}";
    let d = request(tex, None).convert_document().unwrap();
    let yu = d["source"].as_str().unwrap();
    assert!(yu.contains(r"a=1 \numbered"), "{yu}");
    assert!(yu.contains("$$:eq_item\n"), "{yu}");
    assert!(yu.contains(r"\paren_ref:eq_item;"));
    assert_eq!(
        d["map"]["items"][0]["equations"],
        serde_json::json!([
            {"label":"eq:item", "target":"eq_item"}
        ])
    );
    yu_core::yumark::tex_map::verify(&d["map"], tex, yu).unwrap();
}

#[test]
fn beamer_equations_have_independent_forward_links_and_byte_ranges() {
    let tex = r"\documentclass{beamer}
\begin{document}
\begin{frame}[label=intro]{First}
See \eqref{eq:later} on \pageref{eq:later}, also \ref{eq:later}.
% \begin{equation}\label{eq:later}x=b\end{equation}
\begin{equation}\label{eq:first}x=2\end{equation}
\end{frame}
\begin{frame}{Second}
\begin{equation}y=2\label{eq:later}\end{equation}
See \ref{intro} and \eqref{eq:first}.
\end{frame}
\end{document}";
    let d = request(tex, None).convert_document().unwrap();
    let yu = d["source"].as_str().unwrap();
    for s in [
        "$$:eq_first\n    x=2",
        "$$:eq_later\n    y=2",
        r"\paren_ref:eq_later;",
        r"\number_ref:eq_later;",
        r"\page_ref:eq_later;",
        r"\ref:frm_intro;",
    ] {
        assert!(yu.contains(s), "{s} missing in {yu}");
    }
    assert_eq!(d["map"]["items"][1]["equations"][0]["label"], "eq:later");
    assert!(d["map"].get("unresolved_references").is_none());
    yu_core::yumark::tex_map::verify(&d["map"], tex, yu).unwrap();
    for broken in [
        tex.replace(r"\label{eq:later}", r"\label{intro}"),
        tex.replace("y=2", r"\xyzUnknown{x}"),
        tex.replace(r"\label{eq:first}", r"\label{eq:later}"),
    ] {
        let d = request(&broken, None).convert_document().unwrap();
        assert!(
            d["map"]["unresolved_references"]
                .as_array()
                .unwrap()
                .iter()
                .any(|s| s == "eq:later")
        );
        yu_core::yumark::tex_map::verify(&d["map"], &broken, d["source"].as_str().unwrap())
            .unwrap();
    }
}

#[test]
fn parenthesized_titles_and_control_spaces_across_lines() {
    let tex = "\\section{(a) and (b)}\nNext;\\\r\npart,\\\nthen $x$.\n";
    let result = request(tex, None).convert_document().unwrap();
    let yu = result["source"].as_str().unwrap();
    assert!(yu.contains("# (a) and (b)"), "{yu}");
    assert!(yu.contains("Next;\u{a0}part,\u{a0}then $ x $"), "{yu}");
    assert!(!yu.contains(r"\literal("));
    yu_core::yumark::tex_map::verify(&result["map"], tex, yu).unwrap();
}

#[test]
fn document_targets_are_readable_distinct_and_independent_of_their_kind() {
    let tex = r"\documentclass{article}
\begin{document}
See \ref{eq:one}, \ref{eq-one}, \ref{eq_one_2} and \ref{2.1}.
\begin{equation}\label{eq:one}a=1\end{equation}
\begin{equation}\label{eq_one_2}b=2\end{equation}
\begin{equation}\label{eq-one}c=3\end{equation}
\begin{equation}\label{2.1}d=4\end{equation}
\end{document}";
    let d = request(tex, None).convert_document().unwrap();
    let yu = d["source"].as_str().unwrap();
    for id in ["eq_one", "eq_one_2", "eq_one_3", "eq_2_1"] {
        assert_eq!(yu.matches(&format!("$$:{id}\n")).count(), 1, "{yu}");
        assert_eq!(yu.matches(&format!("\\ref:{id};")).count(), 1, "{yu}");
    }
    yu_core::yumark::tex_map::verify(&d["map"], tex, yu).unwrap();
    let tex = r"\documentclass{beamer}
\begin{document}
\begin{frame}[label=texeq1]{Page}
\ref{texeq1} and \eqref{height}.
\begin{equation}\label{height}h=3\end{equation}
\end{frame}
\end{document}";
    let d = request(tex, None).convert_document().unwrap();
    let yu = d["source"].as_str().unwrap();
    assert!(
        yu.contains(r"\ref:frm_texeq1;") && yu.contains(r"\paren_ref:eq_height;"),
        "{yu}"
    );
}
