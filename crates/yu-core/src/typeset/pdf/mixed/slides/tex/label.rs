//! A picture label has no automatic inter-script glue. The font's kern
//! table is used for Latin, the half-width punctuation cells and bearings
//! follow jfm-ujis. Keep the original UTF-8 ranges for selection.
use super::super::super::{Alignment, Content, Error, Glyphs, KrillaGlyph, Paragraph, Shaper};
use std::ops::Range;

fn advance(s: &str, start: usize, end: usize, natural: f32) -> f32 {
    let text = &s[start..end];
    if text == " " && super::super::super::latin::space_factor(&s[..start]) >= 2. {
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

fn shape(
    s: &str,
    range: Range<usize>,
    font: &Shaper<'_, '_>,
    size: f32,
) -> Result<(Vec<KrillaGlyph>, f64), Error> {
    let raw = &s[range.clone()];
    let digits;
    let script = !raw.is_empty() && raw.chars().all(|c| ('₀'..='₉').contains(&c));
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
        let math_pt = (size / (0.7 * PT)).round().clamp(5., 10.);
        let x_height = 0.43055556 * math_pt * PT;
        let height = glyphs
            .iter()
            .filter_map(|g| {
                font.face
                    .glyph_bounding_box(rustybuzz::ttf_parser::GlyphId(g.glyph_id.to_u32() as u16))
            })
            .map(|r| r.y_max)
            .max()
            .unwrap_or_default();
        let h = f32::from(height) * size / font.face.units_per_em() as f32;
        sub_drop = (h - 0.8 * x_height).max(PT) / size;
        if !s[range.end..]
            .chars()
            .next()
            .is_some_and(|c| ('₀'..='₉').contains(&c))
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

pub(in super::super::super) fn append_label(
    target: &mut Glyphs,
    s: &str,
    range: Range<usize>,
    font: &Shaper<'_, '_>,
    em: f64,
    size: f32,
) -> Result<(), Error> {
    let (glyphs, _) = shape(s, range, font, size)?;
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

// Labels in a TeX picture have no automatic Japanese/Latin glue. Measure
// the shaped runs as one box, including ligatures. The vertical reference
// uses the unscaled box, as in a raisebox surrounding a conditional resize.
pub(in super::super::super) fn fit_labels(
    ps: &[Paragraph],
    shapers: &mut [Shaper<'_, '_>],
) -> Result<Option<Vec<Paragraph>>, Error> {
    let mut result: Option<Vec<Paragraph>> = None;
    for (i, p) in ps.iter().enumerate() {
        let Some(mut style) = p.slide_format else {
            continue;
        };
        let Some(measure) = style.label else { continue };
        let mut width = 0.;
        let (mut up, mut down) = (0, 0);
        for (k, run) in p.runs.iter().enumerate() {
            let size = run.size.ok_or(Error::Geometry)?;
            match run.content {
                Content::Text => {
                    let end = p.runs.get(k + 1).map_or(p.text.len(), |r| r.start);
                    let text = &p.text[run.start..end];
                    let shaper = shapers.get_mut(run.face).ok_or(Error::Font)?;
                    let (glyphs, advance) = shape(&p.text, run.start..end, shaper, size)?;
                    width += advance * f64::from(size) * 1000.;
                    if text
                        .chars()
                        .any(|c| matches!(c,'\u{3000}'..='\u{9fff}'|'\u{ff00}'..='\u{ffef}'))
                    {
                        up = up.max((880. * size).round() as u64);
                        down = down.max((120. * size).round() as u64);
                    } else {
                        for g in glyphs {
                            let (a, b) = shaper.ink(&g, size);
                            up = up.max(a);
                            down = down.max(b);
                        }
                    }
                }
                Content::Object(obj) => {
                    width += f64::from(obj.width) * f64::from(size);
                    up = up.max((obj.up as f32 * size).round() as u64);
                    down = down.max((obj.down as f32 * size).round() as u64);
                }
                _ => {
                    return Err(Error::Furniture(
                        "text_box requires inline text or math".into(),
                    ));
                }
            }
        }
        let limit = f64::from(measure);
        let slack = (limit - width).max(0.);
        style.dx += match p.block.align {
            Alignment::Center => (slack / 2.).round() as i32,
            Alignment::Right => slack.round() as i32,
            _ => 0,
        };
        style.baseline = style
            .baseline
            .saturating_add_signed(((up as i64 - down as i64) / 2) as i32);
        let fitted = &mut result.get_or_insert_with(|| ps.to_vec())[i];
        fitted.block.align = Alignment::Left;
        if width > limit {
            let factor = (limit / width) as f32;
            for run in &mut fitted.runs {
                if let Some(size) = &mut run.size {
                    *size *= factor
                }
            }
        }
        fitted.slide_format = Some(style);
    }
    Ok(result)
}
