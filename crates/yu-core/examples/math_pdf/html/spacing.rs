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
