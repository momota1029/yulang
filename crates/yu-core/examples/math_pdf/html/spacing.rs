//! Style commands and source ranges have no width. Keep the visible
//! neighbour until a glyph, an inline box, or a break replaces it.
use std::fmt::Write;
use unicode_segmentation::UnicodeSegmentation;
use yu_core::typeset::pdf::is_japanese_letter;

#[derive(Default)]
pub(super) enum Boundary {
    #[default]
    Other,
    Japanese(u32),
    Formula,
}

impl Boundary {
    pub fn text(&mut self, out: &mut String, text: &str, size: u32) {
        let Some(first) = text.chars().next() else {
            return;
        };
        if matches!(self, Self::Formula) && is_japanese_letter(first) {
            gap(out, size);
        }
        let last = text
            .graphemes(true)
            .next_back()
            .and_then(|s| s.chars().next());
        *self = if last.is_some_and(is_japanese_letter) {
            Self::Japanese(size)
        } else {
            Self::Other
        };
    }

    pub fn formula(&mut self, out: &mut String) {
        if let Self::Japanese(size) = *self {
            gap(out, size);
        }
        *self = Self::Formula;
    }
}

fn gap(out: &mut String, size: u32) {
    write!(
        out,
        "<span data-math-gap='' aria-hidden='true' style='font-size:{size}pt'></span>"
    )
    .unwrap();
}

// Inline-block boundaries allow a line break even before a Japanese
// comma. Keep the real marks in the text stream. Only the punctuation
// immediately touching the formula belongs in its nonbreaking group.
pub(super) struct Slot {
    pub at: usize,
    pub attrs: String,
    pub group: std::ops::Range<usize>,
}

fn mark_bytes<'a>(clusters: impl Iterator<Item = &'a str>, marks: &str) -> usize {
    clusters
        .take_while(|s| s.chars().next().is_some_and(|c| marks.contains(c)))
        .map(str::len)
        .sum()
}

impl super::Formulas<'_> {
    pub(super) fn text(
        &mut self,
        out: &mut String,
        text: &str,
        mut emit: impl FnMut(&mut String, &str) -> Result<(), String>,
    ) -> Result<(), String> {
        use yu_core::typeset::pdf::{JAPANESE_CLOSE, JAPANESE_OPEN};
        if text.is_empty() {
            return emit(out, text);
        }
        let mut rest = text;
        if let Some(slot) = self.positions.last_mut()
            && slot.group.end == out.len()
            && self.cells.last().is_some_and(|cell| !cell.display)
        {
            rest = &text[mark_bytes(text.graphemes(true), JAPANESE_CLOSE)..];
            if rest.len() < text.len() {
                emit(out, &text[..text.len() - rest.len()])?;
                slot.group.end = out.len();
            }
        }
        let body = &rest[..rest.len() - mark_bytes(rest.graphemes(true).rev(), JAPANESE_OPEN)];
        if !body.is_empty() {
            emit(out, body)?;
        }
        if body.len() < rest.len() {
            let start = self
                .opening
                .take()
                .filter(|range| range.end == out.len())
                .map_or(out.len(), |range| range.start);
            emit(out, &rest[body.len()..])?;
            self.opening = Some(start..out.len());
        }
        Ok(())
    }
}

#[cfg(test)]
fn compose(parts: &[&str]) -> String {
    let mut formula = super::Formulas::default();
    let mut page = String::new();
    for text in parts {
        match *text {
            "#" => formula
                .insert(&mut page, "<mi>x</mi>", false, String::new(), false)
                .unwrap(),
            "|" => page.push_str("<br>"),
            value => formula
                .text(&mut page, value, |s, t| {
                    write!(s, "<span>{t}</span>").unwrap();
                    Ok(())
                })
                .unwrap(),
        }
    }
    formula.finish(page, |cells| vec![None; cells.len()])
}

#[test]
fn only_the_touching_punctuation_stays_with_inline_math() {
    let math = "<math display='inline'><mi>x</mi></math>";
    let actual = compose(&["式「", "（", "#", "）", "」、次の式【", "#", "】。終"]);
    assert_eq!(
        actual,
        format!(
            concat!(
                "<span>式</span><span class='yu-keep'><span>「</span><span>（</span>{0}",
                "<span>）</span><span>」、</span></span><span>次の式</span>",
                "<span class='yu-keep'><span>【</span>{0}<span>】。</span></span><span>終</span>"
            ),
            math
        )
    );
    assert_eq!(
        compose(&["「", "#", "#", "。"]),
        format!(
            "<span class='yu-keep'><span>「</span>{math}</span><span class='yu-keep'>{math}<span>。</span></span>"
        )
    );
    for fragments in [
        ["「", "|", "#", "|", "。"],
        ["「", " ", "#", " ", "。"],
        ["式", "A", "#", "B", "終"],
    ] {
        assert!(!compose(&fragments).contains("yu-keep"));
    }
}

#[test]
fn joined_marks_keep_variation_selectors_with_their_bases() {
    let mark = "。\u{fe00}";
    let output = compose(&["#", mark, "後"]);
    assert!(output.contains(&format!("<span>{mark}</span></span><span>後</span>")));
}

#[test]
fn spacing_depends_on_the_text_side_of_each_boundary() {
    for (before, after, sizes) in [
        ("式", "の", vec![10, 12]),
        ("式", "。", vec![10]),
        ("「", "」", vec![]),
        ("円 ", " 個", vec![]),
        ("A", "2", vec![]),
        ("か\u{3099}", "々", vec![10, 12]),
    ] {
        let mut state = Boundary::default();
        let mut out = String::new();
        state.text(&mut out, before, 10);
        state.text(&mut out, "", 11);
        state.formula(&mut out);
        state.formula(&mut out);
        state.text(&mut out, after, 12);
        let mut expected = String::new();
        for size in sizes {
            gap(&mut expected, size);
        }
        assert_eq!(out, expected, "{before}$$ {after}");
    }
}
