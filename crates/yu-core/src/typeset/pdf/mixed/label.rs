//! Shape picture labels and the numeric subscripts of equation tags
//! and their references. A picture has no inter-script glue. The font's kern
//! table is used for Latin, the half-width punctuation cells and bearings
//! follow jfm-ujis. Keep the original UTF-8 ranges for selection.
use super::{Error, Glyphs, KrillaGlyph, Shaper};
use std::ops::Range;

pub(super) fn digit(c: char) -> bool {
    matches!(c, '₀'..='₉')
}

pub(super) fn subscript(s: &str) -> bool {
    !s.is_empty() && s.chars().all(digit)
}

/// A numeric subscript in a literal AMS tag uses the optical design
/// selected by the class. Retain the parent's size for the baseline.
#[derive(Clone, Copy, PartialEq)]
pub(super) struct Script {
    pub face: usize,
    pub size: f32,
    pub base: f32,
}

fn advance(s: &str, start: usize, end: usize, natural: f32) -> f32 {
    let text = &s[start..end];
    if text == " " && super::latin::space_factor(&s[..start]) >= 2. {
        // luaotfload's default extra space is one third of the space.
        return natural * 4. / 3.;
    }
    if text.is_ascii() {
        return natural;
    }
    let mut letters = text.chars();
    let Some(c) = letters.next() else {
        return natural;
    };
    if letters.next().is_some() {
        return natural;
    }
    let next = s[end..].chars().next();
    if "’”〉》」』】〕〗〙〟）］｝｠、，。．".contains(c) {
        // U+3000 is a full JFM cell. A Latin space on the other hand
        // supplies its own glue and suppresses the inter-cell adjustment.
        if next.is_none_or(|n| {
            n.is_ascii_whitespace()
                || "’”〉》」』】〕〗〙〟）］｝｠、，。．・：；「『【（".contains(n)
        }) {
            0.5
        } else {
            1.
        }
    } else if matches!(c,'\u{3000}'..='\u{30ff}'|'\u{3400}'..='\u{9fff}'|'\u{ff01}'..='\u{ff60}') {
        1.
    } else {
        natural
    }
}

pub(super) fn shape(
    s: &str,
    range: Range<usize>,
    font: &Shaper<'_, '_>,
    size: f32,
    parent: Option<f32>,
) -> Result<(Vec<KrillaGlyph>, f64), Error> {
    let raw = &s[range.clone()];
    let digits;
    let script = subscript(raw);
    let data = if script {
        digits = raw
            .chars()
            .map(|c| char::from(b'0' + (u32::from(c) - 0x2080) as u8))
            .collect::<String>();
        digits.as_str()
    } else {
        raw
    };
    let (mut glyphs, _) = font.label(data)?;
    let mut width = 0.;
    let mut sub_drop = 0.;
    if script {
        // TeX's subscript rule uses the greater of sub1 and the height
        // above four fifths of the math x-height (TeXbook, Appendix G).
        // The script box has one scriptspace, even for several digits.
        const PT: f32 = 72. / 72.27;
        let body = parent.unwrap_or_else(|| (size / (0.7 * PT)).round().clamp(5., 10.) * PT);
        let x_height = 0.43055556 * body;
        let height = parent
            .and_then(|_| super::latin::script_height(&mut glyphs, data, (size / PT).round() as u8))
            .unwrap_or_else(|| {
                let height = glyphs
                    .iter()
                    .filter_map(|g| {
                        font.face.glyph_bounding_box(rustybuzz::ttf_parser::GlyphId(
                            g.glyph_id.to_u32() as u16,
                        ))
                    })
                    .map(|r| r.y_max)
                    .max()
                    .unwrap_or_default();
                f32::from(height) / font.face.units_per_em() as f32
            });
        let h = height * size;
        let sub1 = if parent.is_some() && body >= 9.5 * PT {
            0.15 * body
        } else {
            PT
        };
        sub_drop = (h - 0.8 * x_height).max(sub1) / size;
        if !s[range.end..].chars().next().is_some_and(digit)
            && let Some(last) = glyphs.last_mut()
        {
            last.x_advance += 0.5 * PT / size;
        }
    }
    for g in &mut glyphs {
        if script {
            g.text_range.start *= 3;
            g.text_range.end *= 3;
            g.y_offset -= sub_drop;
        }
        g.text_range.start += range.start;
        g.text_range.end += range.start;
        if !script {
            // jfm-ujis classes 105 and 205 use a centred glyph, even
            // when the font's own advance is wider than half a cell.
            let cell = match &s[g.text_range.clone()] {
                "–" | "゠" => Some(0.5),
                "—" => Some(1.),
                "⸺" => Some(2.),
                "⸻" => Some(3.),
                _ => None,
            };
            if let Some(width) = cell {
                g.x_offset += (width - g.x_advance) / 2.;
                g.x_advance = width;
            } else {
                g.x_advance = advance(s, g.text_range.start, g.text_range.end, g.x_advance)
            }
        }
        width += f64::from(g.x_advance);
    }
    Ok((glyphs, width))
}

pub(super) fn append_label(
    target: &mut Glyphs,
    s: &str,
    range: Range<usize>,
    font: &Shaper<'_, '_>,
    em: f64,
    size: f32,
    parent: Option<f32>,
) -> Result<(), Error> {
    let (glyphs, _) = shape(s, range, font, size, parent)?;
    let origin = target.position(target.items.len());
    let mut local = 0.;
    for glyph in glyphs {
        local += f64::from(glyph.x_advance) * em;
        target.ends.push(
            origin
                .checked_add(local.round() as u64)
                .ok_or(Error::Overflow)?,
        );
        target.items.push(glyph);
    }
    Ok(())
}
