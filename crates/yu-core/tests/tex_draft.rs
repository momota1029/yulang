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
    assert!(yu.contains(r"\theorem:texref3{"));
    assert!(yu.contains(r"\ref:texref3;"));
    assert!(yu.contains(r"\proof{"));
    assert!(yu.contains("$$:texref5"));
    assert!(yu.contains(r#"\bib("article")"#));
    assert!(!yu.contains("%{"));
    assert!(yu.contains("frac(1,2)=sqrt(x)"));
    assert!(!yu.contains(r"\embed"));
    let main = PathBuf::from("main.yu");
    let files = [(main.clone(), yu.into())].into();
    let result = thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(move || latex(&main, &files))
        .unwrap()
        .join()
        .unwrap()
        .unwrap_or_else(|e| panic!("{e}\n{yu}"));
    assert!(result.contains("Introduction"));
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
    assert!(yu.contains(r#"\tex_literal("1. Text")"#));
    // The comma belongs to the numerator. A missing denominator still
    // falls back as a unit and must not consume the next formula.
    assert!(yu.contains(r#"$ frac(a","b,c) $"#));
    assert!(yu.contains(r#"\tex_literal("$\\frac{a,b}$")"#));
    yu_core::yumark::tex_map::verify(&d["map"], tex, yu).unwrap();
    assert!(yu.contains(r#"\tex_literal("$x^^2$")"#));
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
    assert_eq!(map["math"]["definitions"][0]["name"], "R");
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
    assert!(draft.contains(r#"\tex_literal("a*b ")"#) || draft.contains(r#"\tex_literal("a*b")"#));
    assert!(draft.contains("# B"));
    assert!(draft.contains(r"\page_setup("));
}
