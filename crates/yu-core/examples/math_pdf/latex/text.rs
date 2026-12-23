use super::{Tex, math};
use std::fmt::Write;
pub(super) fn escape(text: &str) -> Tex {
    let mut out = String::new();
    for c in text.chars() {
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
            // A flattened table uses a box-drawing separator. Latin
            // Modern lacks U+2502, including under XeLaTeX.
            '│' => out.push_str(r"\makebox[1em]{\rule[-.2em]{.04em}{1em}}"),
            '–' => out.push_str("--"),
            '—' => out.push_str("---"),
            '−' => out.push_str(r"\ensuremath{-}"),
            '°' => out.push_str(r"\ensuremath{^\circ}"),
            '×' => out.push_str(r"\ensuremath{\times}"),
            '²' => out.push_str(r"\textsuperscript{2}"),
            '³' => out.push_str(r"\textsuperscript{3}"),
            'α'..='ω' | 'Γ' | 'Δ' | 'Σ' | 'Ω' | 'ℝ' | '≤' | '≥' | '→' | '∞' | '±' => {
                write!(
                    out,
                    r"\ensuremath{{{}}}",
                    math::formula(&format!("<mi>{c}</mi>"))?
                )
                .unwrap()
            }
            _ if c.is_control() => {
                return Err(format!("unsupported character U+{:04X}", u32::from(c)));
            }
            _ => out.push(c),
        }
    }
    Ok(out)
}

// Reserve a disjoint spelling for labels containing punctuation or
// non-ASCII text. Keep ordinary source names legible for editing.
pub(super) fn key(s: &str) -> String {
    if !s.starts_with("yu:")
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b":-._".contains(&b))
    {
        return s.into();
    }
    let mut encoded = "yu:".to_owned();
    for b in s.bytes() {
        write!(encoded, "{b:02x}").unwrap()
    }
    encoded
}
