//! Text accents in an AMS article. Keep the OpenType outline and cluster,
//! but use the TFM advance and the kerning program of the encoded glyph.
//! An OT1 accent is a separate box laid over its base, with explicit
//! kerns on both sides of the mark. It interrupts pair kerning.
use super::{MONO, SMALL_ROMAN, code, kern, metric};
use unicode_normalization::{UnicodeNormalization, char::decompose_canonical};

mod data;

#[derive(Clone, Copy)]
pub(super) enum Letter {
    Plain(u8),
    Composed([i32; 4]),
}

fn record(face: usize, row: [u16; 4]) -> Option<[i32; 4]> {
    let i = face.checked_sub(2)?;
    if i >= data::VALUES[0].len() {
        return None;
    }
    let dims = row.map(|n| data::VALUES[usize::from(n)][i]);
    (dims[0] > 0).then_some(dims)
}

impl Letter {
    pub(super) fn section(face: usize, large: bool) -> Option<Self> {
        let dims = if large && face == 8 {
            data::SECTION_LARGE
        } else {
            record(face, data::SECTION[0])?
        };
        Some(Self::Composed(dims))
    }

    pub(super) fn read(face: usize, lm: bool, text: &str) -> Option<Self> {
        if let Some(n) = code(face, text) {
            return Some(Self::Plain(n));
        }
        if text.is_ascii() || text.len() > 4 || (!lm && (MONO..SMALL_ROMAN).contains(&face)) {
            return None;
        }
        if let Some(fraction) = super::fraction(text) {
            let rows = if lm {
                data::FRACTIONS_LM
            } else {
                data::FRACTIONS
            };
            return record(face, rows[fraction]).map(Self::Composed);
        }
        let mut chars = text.nfc();
        let c = chars.next()?;
        if chars.next().is_some() {
            return None;
        }
        if lm {
            if let Some(slot) = data::slot(c) {
                return Some(Self::Plain(slot));
            }
        } else if let Some(i) = "ßæœøÆŒØ".chars().position(|ch| ch == c) {
            return record(face, data::OT1[i]).map(Self::Composed);
        } else if matches!(c, 'Ł' | 'ł') {
            // OT1 overlays the stroke without advancing the pen.
            let letter = if c == 'Ł' { b'L' } else { b'l' };
            return Self::Plain(letter).metrics(face, false).map(Self::Composed);
        }
        accent(face, lm, c).map(Self::Composed)
    }

    pub(super) fn metrics(self, face: usize, lm: bool) -> Option<[i32; 4]> {
        let n = match self {
            Self::Composed(dims) => return Some(dims),
            Self::Plain(n @ 128..) => return record(face, data::T1[usize::from(n - 128)]),
            Self::Plain(n) => n,
        };
        let [w, h, d] = metric(lm, face, n)?;
        let corrections = if lm {
            super::lmodern::CORRECTION
        } else {
            super::widths::CORRECTION
        };
        let correction = corrections[face - 2][super::column(n)];
        Some([w, h, d, correction])
    }

    pub(super) fn kern(self, face: usize, lm: bool, next: Self) -> i32 {
        let (Self::Plain(left), Self::Plain(right)) = (self, next) else {
            return 0;
        };
        if left < 128 && right < 128 {
            return kern(lm, face, left, right);
        }
        let l = data::CLASSES[0][usize::from(left)];
        let r = data::CLASSES[1][usize::from(right)];
        let word = data::KERN[usize::from(l)][usize::from(r)];
        data::VALUES[usize::from(word)][face - 2]
    }
}

fn accent(face: usize, lm: bool, c: char) -> Option<[i32; 4]> {
    let mut parts = ['\0'; 2];
    let mut count = 0;
    decompose_canonical(c, |ch| {
        if count < parts.len() {
            parts[count] = ch;
        }
        count += 1;
    });
    let [base, mark] = parts;
    if count != 2 || !base.is_ascii_alphabetic() {
        return None;
    }
    let i = match mark {
        '\u{300}' => 0,
        '\u{301}' => 1,
        '\u{302}' => 2,
        '\u{303}' => 3,
        '\u{308}' => 4,
        '\u{30b}' => 5,
        '\u{30a}' => 6,
        '\u{30c}' => 7,
        '\u{306}' => 8,
        '\u{304}' => 9,
        '\u{307}' => 10,
        '\u{327}' => 11,
        _ => return None,
    };
    let (marks, ex) = if lm {
        (data::T1_MARKS, data::T1_X_HEIGHT)
    } else {
        (data::OT1_MARKS, data::OT1_X_HEIGHT)
    };
    let [w, h, d, italic] = match base {
        'i' => record(face, marks[12])?,
        'j' => record(face, marks[13])?,
        _ => Letter::Plain(base as u8).metrics(face, lm)?,
    };
    let [_, top, depth, _] = record(face, marks[i])?;
    // TeX raises the accent by the base height minus the x-height.
    // LaTeX keeps the cedilla underneath, even below a capital.
    let shift = if i == 11 {
        0
    } else {
        h - data::VALUES[ex][face - 2]
    };
    Some([w, h.max(top + shift), d.max(depth - shift), italic])
}

#[test]
fn ot1_accents_interrupt_kerning_and_t1_pairs_follow_the_ec_program() {
    for modern in [false, true] {
        let read = |text| Letter::read(2, modern, text).unwrap();
        assert_eq!(
            read("ó").kern(2, modern, read("d")),
            if modern { 29128 } else { 0 }
        );
        assert_eq!(
            read("T").kern(2, modern, read("é")),
            if modern { -58254 } else { 0 }
        );
        let dim = |text| read(text).metrics(2, modern).unwrap();
        assert_eq!(dim("é"), dim("e\u{301}"));
        assert_eq!(dim("é")[0], dim("e")[0]);
        assert!(dim("É")[1] > dim("é")[1]);
        assert!(dim("ç")[2] > dim("c")[2]);
        assert!(Letter::read(2, modern, "éx").is_none());
    }
}
