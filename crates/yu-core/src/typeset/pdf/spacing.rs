//! Japanese spacing at glyph cluster boundaries. A gap belongs to the
//! glyph on its right for measurement and to the left advance for drawing.
use super::{Error, Glyphs};
use crate::typeset::{Advance, Paragraph};
use unicode_script::{Script, UnicodeScript};

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Gap {
    Fixed,
    Tight(u32),
    Quarter(u32),
    Stretch(u32),
}

pub(super) fn measure(
    g: &mut Glyphs,
    text: &str,
    start: usize,
    width: usize,
    em: impl Fn(usize, usize, bool) -> u32,
) -> Advance {
    let mut result = Advance::plain(width);
    for i in start..g.items.len() {
        let gap = gap_before(g, text, i, &em);
        match gap {
            Gap::Tight(w) if i == start => result.join = w as usize,
            Gap::Tight(w) => result.width -= w as usize,
            Gap::Quarter(w) if i == start => result.pad = w as usize,
            Gap::Quarter(w) => result.width += w as usize,
            Gap::Stretch(_) if i == start => result.before = true,
            Gap::Stretch(_) => result.tracks += 1,
            Gap::Fixed => {}
        }
        g.gaps.push(gap);
    }
    // ArticleFrame.opening: move only the candidate start, keeping the
    // cumulative end fixed. The pad restores this width inside a line.
    if start < g.items.len() && is_opening(g, text, start) {
        let cut = (em(start, start, false) / 2) as usize;
        result.width -= cut;
        result.pad += cut;
    }
    result
}

pub(super) fn is_opening(g: &Glyphs, text: &str, i: usize) -> bool {
    g.trim_open
        && g.items[i].x_advance == 1.
        && text[g.items[i].text_range.clone()]
            .chars()
            .next()
            .is_some_and(|ch| matches!(classify(ch), Class::Open))
}

fn gap_before(g: &Glyphs, text: &str, i: usize, em: &impl Fn(usize, usize, bool) -> u32) -> Gap {
    if i == 0 {
        return Gap::Fixed;
    }
    let (left, right) = (&g.items[i - 1], &g.items[i]);
    if left.text_range.end != right.text_range.start {
        return Gap::Fixed;
    }
    // ID zero is reserved for inline objects. Text shaping rejects .notdef.
    let object = krilla::text::GlyphId::new(0);
    if left.glyph_id == object || right.glyph_id == object {
        let other = if left.glyph_id == object { right } else { left };
        return if text[other.text_range.clone()]
            .chars()
            .next()
            .is_some_and(is_letter)
        {
            let (body, math) = if left.glyph_id == object {
                (i, i - 1)
            } else {
                (i - 1, i)
            };
            Gap::Quarter(em(body, math, true) / 4)
        } else {
            Gap::Fixed
        };
    }
    let class = |j: usize| {
        text[g.items[j].text_range.clone()]
            .chars()
            .next()
            .map(classify)
    };
    match (class(i - 1), class(i)) {
        (Some(Class::Letter), Some(Class::Western)) => Gap::Quarter(em(i - 1, i - 1, false) / 4),
        (Some(Class::Western), Some(Class::Letter)) => Gap::Quarter(em(i, i, false) / 4),
        (Some(Class::Western), _) | (_, Some(Class::Western)) => Gap::Fixed,
        (Some(Class::Close), Some(Class::Close | Class::Open))
        | (Some(Class::Open), Some(Class::Open))
            if left.x_advance == 1.0 && right.x_advance == 1.0 =>
        {
            Gap::Tight(em(i - 1, i, false) / 2)
        }
        (Some(Class::Other) | None, _) | (_, Some(Class::Other) | None) => Gap::Fixed,
        _ => Gap::Stretch(em(i - 1, i, false) / 8),
    }
}

enum Class {
    Open,
    Close,
    Letter,
    Western,
    Japanese,
    Other,
}

/// A Han or kana letter that takes a quarter em next to inline math or Latin text.
pub fn is_letter(c: char) -> bool {
    matches!(
        c.script(),
        Script::Han | Script::Hiragana | Script::Katakana
    ) || "々〆〇ー".contains(c)
}

// The TeX layout and the general line breaker must agree on the
// alphabet of a Latin word. Fullwidth Latin letters take Japanese cells.
pub(super) fn western(c: char) -> bool {
    c.is_ascii_alphanumeric()
        || matches!(c, '¼' | '½' | '¾')
        || (!c.is_ascii()
            && c.script() == Script::Latin
            && c.is_alphabetic()
            && !matches!(c, 'Ａ'..='Ｚ' | 'ａ'..='ｚ'))
}

/// Full-width punctuation shared by PDF spacing and inline HTML formulas.
pub const JAPANESE_OPEN: &str = "「『（［｛〔〈《【〖〘〚";
pub const JAPANESE_CLOSE: &str = "」』）］｝〕〉》】〗〙〛、。，．";

/// Arrows available as full-width text in the Japanese jsclasses fonts.
/// Other mathematical arrows may have no corresponding Japanese glyph.
pub fn is_japanese_arrow(c: char) -> bool {
    matches!(
        c,
        '←' | '↑' | '→' | '↓' | '↔' | '↖' | '↗' | '↘' | '↙' | '⇐' | '⇒' | '⇔'
    )
}

fn classify(c: char) -> Class {
    if JAPANESE_OPEN.contains(c) {
        Class::Open
    } else if JAPANESE_CLOSE.contains(c) {
        Class::Close
    } else if is_letter(c) {
        Class::Letter
    } else if western(c) {
        Class::Western
    } else if "・：；！？…‥〜".contains(c) {
        Class::Japanese
    } else {
        Class::Other
    }
}

// Water filling with per-boundary caps. Uniform lines take one pass;
// otherwise find the largest affordable common share by binary search.
fn distribute(gaps: &[Gap], slack: u32) -> (u32, u32) {
    let caps = gaps.iter().filter_map(|g| match g {
        Gap::Stretch(limit) => Some(*limit),
        _ => None,
    });
    let mut min = u32::MAX;
    let mut max = 0;
    let mut count = 0u64;
    for cap in caps.clone() {
        min = min.min(cap);
        max = max.max(cap);
        count += 1;
    }
    if count == 0 {
        return (0, 0);
    }
    let mean = (u64::from(slack) / count) as u32;
    if mean < min {
        return (mean, (u64::from(slack) % count) as u32);
    }
    if min == max {
        return (max, 0);
    }
    let cost = |share| {
        caps.clone()
            .map(|cap| u64::from(cap.min(share)))
            .sum::<u64>()
    };
    let mut lo = min;
    let mut hi = max;
    while lo < hi {
        let mid = lo + (hi - lo).div_ceil(2);
        if cost(mid) <= u64::from(slack) {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    (lo, slack - cost(lo) as u32)
}

/// Recompute pen positions once, before constructing link rectangles.
/// Hidden trailing spaces still occupy positions in the paragraph array.
pub(super) fn align(
    g: &mut Glyphs,
    text: &str,
    paragraph: &Paragraph,
    justify: impl Fn(usize) -> Option<u32>,
    em: impl Fn(usize) -> f64,
) -> Result<(), Error> {
    let mut pos = 0u64;
    let mut prev = 0u64;
    let mut a = 0;
    for (line_no, line) in paragraph.lines.iter().enumerate() {
        let b = g.boundary(line.visible_end).ok_or(Error::Geometry)?;
        let end = g.boundary(line.source.end).ok_or(Error::Geometry)?;
        let hard = text[line.visible_end..line.source.end]
            .chars()
            .any(|c| c != ' ');
        let (share, mut extra) = if let Some(width) = justify(line_no)
            && !hard
            && line.source.end < text.len()
            && b > a
        {
            distribute(&g.gaps[a + 1..b], width - line.columns)
        } else {
            (0, 0)
        };
        let mut spent = 0;
        let before = pos;
        for i in a..end {
            let raw = g.ends[i];
            let mut advance = (raw - prev) as usize;
            prev = raw;
            if i + 1 < b {
                match g.gaps[i + 1] {
                    Gap::Tight(w) => advance -= w as usize,
                    Gap::Quarter(w) => advance += w as usize,
                    Gap::Stretch(limit) => {
                        let bonus = u32::from(limit > share && extra > 0);
                        let add = share.min(limit) + bonus;
                        extra -= bonus;
                        spent += add;
                        advance += add as usize;
                    }
                    Gap::Fixed => {}
                }
            }
            let trim = i == a && i < b && is_opening(g, text, i);
            if trim {
                let cut = em(i).round() as u32 / 2;
                advance -= cut as usize;
                g.items[i].x_offset -= cut as f32 / em(i) as f32;
            }
            if trim || i + 1 < b {
                g.items[i].x_advance = advance as f32 / em(i) as f32;
            }
            pos = pos.checked_add(advance as u64).ok_or(Error::Overflow)?;
            g.ends[i] = pos;
            if i + 1 == b {
                debug_assert_eq!(pos - before, line.columns as u64 + spent as u64);
            }
        }
        a = end;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{Gap::*, distribute};

    #[test]
    fn opening_after_a_break_preserves_the_unbroken_advance() {
        use super::{Glyphs, align, measure};
        use crate::typeset::{Line, Paragraph};
        use krilla::text::{GlyphId, KrillaGlyph};

        let text = "春「『風";
        let mut g = Glyphs {
            trim_open: true,
            ..Glyphs::default()
        };
        for (i, _) in text.char_indices() {
            g.items.push(KrillaGlyph::new(
                GlyphId::new(1),
                1.,
                0.,
                0.,
                0.,
                i..i + 3,
                None,
            ));
            g.ends.push((g.items.len() * 1000) as u64);
        }
        // At the second piece, subtract one half-em for the pair of
        // openers and another only when it starts a new line.
        g.gaps.push(Fixed);
        let m = measure(&mut g, text, 1, 3000, |_, _, _| 1000);
        assert_eq!((m.width, m.width + m.pad), (2000, 2500));
        let p = Paragraph {
            lines: vec![
                Line {
                    source: 0..3,
                    visible_end: 3,
                    columns: 1000,
                },
                Line {
                    source: 3..12,
                    visible_end: 12,
                    columns: 2000,
                },
            ],
            squared_slack: 0,
        };
        align(&mut g, text, &p, |_| None, |_| 1000.).unwrap();
        assert_eq!(g.items[1].x_offset, -0.5);
        assert_eq!(g.items[2].x_offset, 0.);
        assert_eq!(g.position(4), 3000);
    }

    #[test]
    fn redistribute_only_the_remainder_of_saturated_gaps() {
        let gaps = [Stretch(4), Fixed, Stretch(1), Stretch(6)];
        assert_eq!(distribute(&gaps, 2), (0, 2));
        assert_eq!(distribute(&gaps, 6), (2, 1));
        assert_eq!(distribute(&gaps, 10), (5, 0));
        assert_eq!(distribute(&gaps, 11).0, 6);
        assert_eq!(distribute(&[Tight(1), Quarter(1)], 8), (0, 0));
    }
}

#[test]
fn accented_names_take_latin_spacing_but_fullwidth_forms_keep_their_cells() {
    assert!("ErdősŚwiatÅngströmÆsirĐặngŁódź".chars().all(western));
    assert!("ＡＢＺａｂｚあ数カ（）".chars().all(|c| !western(c)));
}
