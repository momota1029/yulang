use super::{Tex, math};
use std::fmt::Write;
pub(super) fn escape(text: &str) -> Tex {
    encode(text, false)
}

pub(super) fn heading(text: &str) -> Tex {
    encode(text, true)
}

fn encode(text: &str, heading: bool) -> Tex {
    let mut out = String::new();
    for c in text.chars() {
        let start = out.len();
        match c {
            '\\' => out.push_str(r"\textbackslash{}"),
            '{' | '}' | '$' | '%' | '#' | '&' | '_' => {
                out.push('\\');
                out.push(c);
            }
            '^' => out.push_str(r"\textasciicircum{}"),
            '~' => out.push_str(r"\textasciitilde{}"),
            '\t' | '\n' | '\r' | '\u{3000}' => out.push(' '),
            '\u{a0}' => out.push('~'),
            '\u{2009}' => out.push_str(r"\,"),
            '□' => out.push_str(r"\ensuremath{\square}"),
            '■' => out.push_str(r"\ensuremath{\blacksquare}"),
            '▶' => out.push_str(r"\ensuremath{\blacktriangleright}"),
            '▷' => out.push_str(r"\ensuremath{\triangleright}"),
            '○' => out.push_str(r"\ensuremath{\bigcirc}"),
            '△' => out.push_str(r"\ensuremath{\triangle}"),
            // A flattened table uses a box-drawing separator. Latin
            // Modern lacks U+2502, including under XeLaTeX.
            '│' => out.push_str(r"\makebox[1em]{\rule[-.2em]{.04em}{1em}}"),
            '–' => out.push_str("--"),
            '—' => out.push_str("---"),
            '“' => out.push_str("``"),
            '”' => out.push_str("''"),
            '‘' => out.push_str(r"\textquoteleft{}"),
            '’' => out.push_str(r"\textquoteright{}"),
            '―' => out.push_str(r"\textemdash{}"),
            '−' => out.push_str(r"\ensuremath{-}"),
            '°' => out.push_str(r"\ensuremath{^\circ}"),
            '¼' => out.push_str(r"\textonequarter{}"),
            '½' => out.push_str(r"\textonehalf{}"),
            '¾' => out.push_str(r"\textthreequarters{}"),
            '×' => out.push_str(r"\ensuremath{\times}"),
            '₀'..='₉' => write!(out, r"\textsubscript{{{}}}", u32::from(c) - 0x2080).unwrap(),
            '²' => out.push_str(r"\textsuperscript{2}"),
            '³' => out.push_str(r"\textsuperscript{3}"),
            // Labels, headings and table cells can contain unmarked symbols.
            // XeLaTeX's Latin text fonts do not include most of them.
            'Α'..='ω'
            | 'ϐ'..='Ͽ'
            | '±'
            | '÷'
            | '℀'..='⋿'
            | '⟀'..='⟿'
            | '⤀'..='⫿'
            | '\u{1d400}'..='\u{1d7ff}' => {
                if let Ok(symbol) = math::text_symbol(c) {
                    write!(out, r"\ensuremath{{{symbol}}}").unwrap()
                } else {
                    out.push(c)
                }
            }
            _ if c.is_control() => {
                return Err(format!("unsupported character U+{:04X}", u32::from(c)));
            }
            _ => out.push(c),
        }
        // The author typed a single Unicode symbol. Use the math font
        // for ink and keep the original scalar for the PDF outline.
        if heading && out[start..].starts_with(r"\ensuremath{") {
            out.insert_str(start, r"\texorpdfstring{");
            write!(out, "}}{{{c}}}").unwrap();
        }
    }
    Ok(out)
}

// TeX normally has no usable hyphenation points inside typewriter text.
// Allow breaks within long paths and revision identifiers without adding
// visible hyphens, or interpreting consecutive hyphens as a dash.
pub(super) fn code(text: &str) -> Tex {
    // Let LaTeX find the break points in long paths and qualified
    // identifiers. Keep the underlying token intact for other editors.
    // A run of reference names in a paragraph (e.g. thm:main-result,
    // lem:second-case) can overflow even when each name is quite short.
    // A source citation often appends a line range after the path.
    // Keep that space out of \nolinkurl, which would eat it.
    use yu_core::typeset::pdf::mixed::Typewriter;
    if Typewriter::private_identifier(text) || Typewriter::hyphenated_path(text) {
        return Ok(format!(r"\texttt{{{}}}", escape(text)?));
    }
    if let Some(first) = Typewriter::identifier(text) {
        let tail = &text[first.len()..];
        let mut out = format!(r"\nolinkurl{{{first}}}");
        if !tail.is_empty() {
            out.push_str(&typewriter(tail)?);
        }
        return Ok(out);
    }
    typewriter(text)
}

pub(super) fn typewriter(text: &str) -> Tex {
    typewriter_text(text, true)
}

pub(super) fn fixed_typewriter(text: &str) -> Tex {
    typewriter_text(text, false)
}

fn typewriter_text(text: &str, allow_breaks: bool) -> Tex {
    let mut out = String::from(r"\texttt{");
    for word in text.split_inclusive(char::is_whitespace) {
        let long = allow_breaks && word.len() >= 32 && word.is_ascii();
        let mut start = 0;
        for (i, c) in word.char_indices() {
            let at = i + c.len_utf8();
            let dash = c == '-' && word[at..].starts_with('-');
            let split = long
                && word.len() - at >= 4
                && (matches!(c, '/' | '-' | '_' | '.') || at - start >= 16);
            if !dash && !split {
                continue;
            }
            out.push_str(&escape(&word[start..at])?);
            if split {
                out.push_str(r"\allowbreak{}")
            } else {
                out.push_str("{}")
            }
            start = at;
        }
        out.push_str(&escape(&word[start..])?);
    }
    out.push('}');
    Ok(out)
}

#[test]
fn typewriter_and_url_breaks_are_independent() {
    let name = "sec:auxiliary-claim";
    assert_eq!(code(name).unwrap(), r"\nolinkurl{sec:auxiliary-claim}");
    assert_eq!(
        fixed_typewriter(name).unwrap(),
        r"\texttt{sec:auxiliary-claim}"
    );
    let path = "path/to/revision_2026--A/another-document.tex";
    assert_eq!(
        fixed_typewriter(path).unwrap(),
        r"\texttt{path/to/revision\_2026-{}-A/another-document.tex}"
    );
}

#[test]
fn private_names_remain_single_tokens_but_paths_can_wrap() {
    assert_eq!(
        code("_analyze_sample_covariance_matrix").unwrap(),
        r"\texttt{\_analyze\_sample\_covariance\_matrix}"
    );
    assert!(
        code("_suite/submodule/driver.rs")
            .unwrap()
            .starts_with(r"\nolinkurl{")
    );
    assert!(
        code(&format!("_{}", "long_".repeat(16)))
            .unwrap()
            .starts_with(r"\nolinkurl{")
    );
}

#[test]
fn code_may_wrap_without_changing_the_text() {
    let folder = "books/lecture-notes/week-one/outline";
    assert_eq!(code(folder).unwrap(), format!(r"\texttt{{{folder}}}"));
    for path in [
        "papers/long--title/notes",
        "papers/short-title/section_notes",
        "papers/thisdirectoryhasmorethanthirtytwoletters-title/notes",
    ] {
        assert_eq!(code(path).unwrap(), format!(r"\nolinkurl{{{path}}}"));
    }
    let path = "papers/a--b/section_12/results.tex";
    assert_eq!(code(path).unwrap(), format!(r"\nolinkurl{{{path}}}"));
    assert_eq!(
        code(&format!("{path} (11--23)")).unwrap(),
        format!(r"\nolinkurl{{{path}}}\texttt{{ (11-{{}}-23)}}")
    );
    assert_eq!(
        code("metric_estimation").unwrap(),
        r"\nolinkurl{metric_estimation}"
    );
    assert!(
        code(&format!("{path} % {{rest}}"))
            .unwrap()
            .ends_with(r"\texttt{ \% \{rest\}}")
    );
    assert_eq!(
        code("lem:measurement-transfer").unwrap(),
        r"\nolinkurl{lem:measurement-transfer}"
    );
    assert_eq!(code("thm:main").unwrap(), r"\texttt{thm:main}");
    assert_eq!(
        code("vectors[:,1:m+1]").unwrap(),
        r"\nolinkurl{vectors[:,1:m+1]}"
    );
    assert_eq!(code("v[i,j]").unwrap(), r"\texttt{v[i,j]}");
    for unsafe_path in [
        r"long_name[i,\bad]",
        r"papers/a--b/unsafe}.tex\oops",
        "papers/a--b/not%a-comment.tex",
    ] {
        assert!(!code(unsafe_path).unwrap().contains(r"\nolinkurl"));
    }
    assert_eq!(code("--help & a_b").unwrap(), r"\texttt{-{}-help \& a\_b}");
    let id = "f6a60342201604ee53d6ef623c893e5d31af638c";
    let output = code(id).unwrap();
    assert!(output.contains(r"\allowbreak{}"));
    assert_eq!(
        output.replace(r"\allowbreak{}", ""),
        format!(r"\texttt{{{id}}}")
    );
}

// Keep citation keys independent of the spelling restored for labels.
pub(super) fn key(s: &str) -> String {
    identifier(s, b":-._")
}

pub(super) fn label_key(s: &str) -> String {
    identifier(s, b":-._/=")
}

// Reserve a disjoint spelling for other punctuation and non-ASCII text.
fn identifier(s: &str, punctuation: &[u8]) -> String {
    if !s.starts_with("yu:")
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || punctuation.contains(&b))
    {
        return s.into();
    }
    let mut encoded = "yu:".to_owned();
    for b in s.bytes() {
        write!(encoded, "{b:02x}").unwrap()
    }
    encoded
}
