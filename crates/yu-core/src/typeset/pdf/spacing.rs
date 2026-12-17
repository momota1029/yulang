//! Japanese spacing at glyph cluster boundaries. A gap belongs to the
//! glyph on its right for measurement and to the left advance for drawing.
use super::{Error, Glyphs};
use crate::typeset::{Advance, Paragraph};
use unicode_script::{Script, UnicodeScript};

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Gap {
    Fixed,
    Tight,
    Quarter,
    Stretch,
}

pub(super) fn measure(
    g: &mut Glyphs,
    text: &str,
    start: usize,
    width: usize,
    em: usize,
) -> Advance {
    let mut result = Advance::plain(width);
    for i in start..g.items.len() {
        let gap = gap_before(g, text, i);
        if gap == Gap::Tight {
            if i == start {
                result.join = em / 2;
            } else {
                result.width -= em / 2;
            }
        }
        if gap == Gap::Quarter {
            if i == start {
                result.pad = em / 4;
            } else {
                result.width += em / 4;
            }
        }
        if gap == Gap::Stretch {
            if i == start {
                result.before = true;
            } else {
                result.tracks += 1;
            }
        }
        g.gaps.push(gap);
    }
    result
}

fn gap_before(g: &Glyphs, text: &str, i: usize) -> Gap {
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
            Gap::Quarter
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
        (Some(Class::Close), Some(Class::Close | Class::Open))
        | (Some(Class::Open), Some(Class::Open))
            if left.x_advance == 1.0 && right.x_advance == 1.0 =>
        {
            Gap::Tight
        }
        (Some(Class::Other) | None, _) | (_, Some(Class::Other) | None) => Gap::Fixed,
        _ => Gap::Stretch,
    }
}

enum Class {
    Open,
    Close,
    Japanese,
    Other,
}

fn is_letter(c: char) -> bool {
    matches!(
        c.script(),
        Script::Han | Script::Hiragana | Script::Katakana
    ) || "々〆〇ー".contains(c)
}

fn classify(c: char) -> Class {
    if "「『（［｛〔〈《【〖〘〚".contains(c) {
        Class::Open
    } else if "」』）］｝〕〉》】〗〙〛、。，．".contains(c) {
        Class::Close
    } else if is_letter(c) || "・：；！？…‥〜".contains(c) {
        Class::Japanese
    } else {
        Class::Other
    }
}

/// Recompute pen positions once, before constructing link rectangles.
/// Hidden trailing spaces still occupy positions in the paragraph array.
pub(super) fn align(
    g: &mut Glyphs,
    text: &str,
    paragraph: &Paragraph,
    width: u32,
    em: usize,
) -> Result<(), Error> {
    let mut pos = 0u64;
    let mut prev = 0u64;
    let mut a = 0;
    for line in &paragraph.lines {
        let b = g.boundary(line.visible_end).ok_or(Error::Geometry)?;
        let end = g.boundary(line.source.end).ok_or(Error::Geometry)?;
        let hard = text[line.visible_end..line.source.end]
            .chars()
            .any(|c| c != ' ');
        let count = if !hard && line.source.end < text.len() && b > a {
            g.gaps[a + 1..b]
                .iter()
                .filter(|&&gap| gap == Gap::Stretch)
                .count()
        } else {
            0
        };
        let slack = (width - line.columns) as usize;
        let budget = slack.min(count.saturating_mul(em / 8));
        let share = budget.checked_div(count).unwrap_or(0);
        let mut extra = budget - share * count;
        let before = pos;
        for i in a..end {
            let raw = g.ends[i];
            let mut advance = (raw - prev) as usize;
            prev = raw;
            if i + 1 < b {
                match g.gaps[i + 1] {
                    Gap::Tight => advance -= em / 2,
                    Gap::Quarter => advance += em / 4,
                    Gap::Stretch => {
                        advance += share + usize::from(extra > 0);
                        extra = extra.saturating_sub(1);
                    }
                    Gap::Fixed => {}
                }
                g.items[i].x_advance = advance as f32 / em as f32;
            }
            pos = pos.checked_add(advance as u64).ok_or(Error::Overflow)?;
            g.ends[i] = pos;
            if i + 1 == b {
                debug_assert_eq!(pos - before, line.columns as u64 + budget as u64);
            }
        }
        a = end;
    }
    Ok(())
}
