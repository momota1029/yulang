//! Staged paragraph layout with indivisible, premeasured inline objects.
//! Heights are in thousandths of a point. Horizontal positions stay in
//! body-font units, just as in the fixed-leading renderer.
use super::{Error, Geometry, Glyphs, Settings, Shaper, draw, spacing};
use crate::{pagination, typeset};
use krilla::{
    Data,
    geom::Point,
    page::PageSettings,
    paint::Fill,
    surface::Surface,
    text::{Font, GlyphId, KrillaGlyph},
};
use std::{num::NonZeroU32, ops::Range};

/// An immutable object in thousandths of the surrounding em.
#[derive(Clone, Copy, Debug)]
pub struct Object {
    pub id: usize,
    pub width: u32,
    pub up: u32,
    pub down: u32,
}

#[derive(Default)]
pub struct Paragraph {
    text: String,
    objects: Vec<(usize, Object)>,
    centered: bool,
}

impl Paragraph {
    pub fn text(&mut self, text: &str) {
        self.text.push_str(text);
    }
    pub fn object(&mut self, object: Object) {
        self.objects.push((self.text.len(), object));
        // U+FFFC supplies Unicode line-breaking context. Only offsets in
        // objects are replaced, never a literal U+FFFC in the manuscript.
        self.text.push('\u{fffc}');
    }
    pub fn display(object: Object) -> Self {
        let mut p = Self {
            centered: true,
            ..Self::default()
        };
        p.object(object);
        p
    }
}

struct Row {
    paragraph: usize,
    glyphs: Range<usize>,
    objects: Range<usize>,
    up: u64,
    down: u64,
    baseline: u64,
}

fn pages(
    rows: &mut [Row],
    lengths: &[NonZeroU32],
    height: NonZeroU32,
    leading: NonZeroU32,
    gap: u32,
) -> Result<pagination::Layout, Error> {
    let mut previous: Option<&Row> = None;
    for row in rows.iter_mut() {
        if row.up.saturating_add(row.down) > u64::from(height.get()) {
            return Err(typeset::Error::NoPagination.into());
        }
        if let Some(prev) = previous {
            let step = u64::from(leading.get()).max(prev.down + u64::from(gap) + row.up);
            row.baseline = prev.baseline.checked_add(step).ok_or(Error::Overflow)?;
        }
        previous = Some(row);
    }
    // Each page starts a fresh baseline chain. Subtraction cancels the
    // distance across the cut, including any clearance for tall boxes.
    let used = |i: usize, j: usize| {
        let a = &rows[i];
        let b = &rows[j - 1];
        a.up + (b.baseline - a.baseline) + b.down
    };
    let max_rows = (height.get() / leading).saturating_add(1);
    pagination::paginate_by(height, lengths, rows.len(), max_rows, used)
        .map_err(typeset::Error::Resource)?
        .ok_or(typeset::Error::NoPagination.into())
}

fn prepare<'a>(
    p: &'a Paragraph,
    index: usize,
    shaper: &mut Shaper<'_, 'a>,
    geo: &Geometry<'_>,
    budget: &mut usize,
    rows: &mut Vec<Row>,
) -> Result<(Glyphs, NonZeroU32), Error> {
    let em = shaper.face.units_per_em() as usize;
    let mut g = Glyphs::default();
    let mut objects = p.objects.iter().peekable();
    let mut positions = Vec::with_capacity(p.objects.len());
    let pieces = typeset::measure(
        &p.text,
        index,
        geo.width.get(),
        *budget,
        &mut |i, start, text| {
            let before = g.items.len();
            let mut offset = start;
            let end = start + text.len();
            let mut width = 0;
            while let Some(&(at, obj)) = objects.next_if(|(at, _)| *at < end) {
                width += shaper.append(&mut g, i, offset, &p.text[offset..at])?;
                offset = at + '\u{fffc}'.len_utf8();
                let advance = (u64::from(obj.width) * em as u64).div_ceil(1000);
                let pos = g
                    .position(g.items.len())
                    .checked_add(advance)
                    .ok_or(Error::Overflow)?;
                positions.push(g.items.len());
                // The text shaper rejects glyph 0. Slice around this slot at
                // paint time; the mark must never appear in the PDF text.
                g.items.push(KrillaGlyph::new(
                    GlyphId::new(0),
                    advance as f32 / em as f32,
                    0.,
                    0.,
                    0.,
                    at..offset,
                    None,
                ));
                g.ends.push(pos);
                width += usize::try_from(advance).map_err(|_| Error::Overflow)?;
            }
            width += shaper.append(&mut g, i, offset, &p.text[offset..end])?;
            Ok::<_, Error>(spacing::measure(&mut g, &p.text, before, width, em))
        },
    )?;
    *budget -= pieces.len();
    let para = typeset::wrap(&pieces, geo.width.get())?;
    spacing::align(&mut g, &p.text, &para, geo.width.get(), em)?;
    let mut k = 0;
    for line in &para.lines {
        let a = g.boundary(line.source.start).ok_or(Error::Geometry)?;
        let b = g.boundary(line.visible_end).ok_or(Error::Geometry)?;
        let first = k;
        let mut up = (geo.ascent * 1000.).ceil() as u64;
        let mut down = (geo.descent * 1000.).ceil() as u64;
        while k < positions.len() && positions[k] < b {
            let obj = p.objects[k].1;
            up = up.max((f64::from(obj.up) * f64::from(geo.settings.size)).ceil() as u64);
            down = down.max((f64::from(obj.down) * f64::from(geo.settings.size)).ceil() as u64);
            k += 1;
        }
        rows.push(Row {
            paragraph: index,
            glyphs: a..b,
            objects: first..k,
            up,
            down,
            baseline: 0,
        });
    }
    let count = u32::try_from(para.lines.len())
        .ok()
        .and_then(NonZeroU32::new)
        .ok_or(Error::Overflow)?;
    Ok((g, count))
}

/// Break Japanese text with inline objects, then paginate the resulting
/// lines. The paint callback is invoked once per placed object, after search.
/// Its arguments are the surface, object ID and baseline x and y in points.
pub fn render(
    paragraphs: &[Paragraph],
    font: Vec<u8>,
    s: &Settings,
    min_gap: f32,
    max_pieces: usize,
    mut paint: impl FnMut(&mut Surface<'_>, usize, f32, f32),
) -> Result<Vec<u8>, Error> {
    if paragraphs.is_empty() {
        return Err(Error::Empty);
    }
    if !s.japanese || s.joint || s.manuscript.is_some() || !min_gap.is_finite() || min_gap < 0. {
        return Err(Error::Geometry);
    }
    let data: Data = font.into();
    let font = Font::new(data.clone(), 0).ok_or(Error::Font)?;
    let mut shaper = Shaper::new(data.as_ref())?;
    let geo = Geometry::new(s, &shaper)?;
    let mut rows = Vec::new();
    let mut lengths = Vec::new();
    let mut shaped = Vec::new();
    let mut budget = max_pieces;
    for (i, p) in paragraphs.iter().enumerate() {
        let (g, len) = prepare(p, i, &mut shaper, &geo, &mut budget, &mut rows)?;
        lengths.push(len);
        shaped.push(g);
    }
    let height = NonZeroU32::new(((s.height - 2. * s.margin_y) * 1000.).floor() as u32)
        .ok_or(Error::Geometry)?;
    let leading = NonZeroU32::new((s.leading * 1000.).ceil() as u32).ok_or(Error::Geometry)?;
    let layout = pages(
        &mut rows,
        &lengths,
        height,
        leading,
        (min_gap * 1000.).ceil() as u32,
    )?;
    let mut pdf = krilla::Document::new();
    let mut offset = 0;
    let header = s
        .running_title
        .as_deref()
        .map(|t| shaper.label(t))
        .transpose()?;
    for (index, count) in layout.lines.into_iter().enumerate() {
        let mut page =
            pdf.start_page_with(PageSettings::from_wh(s.width, s.height).ok_or(Error::Geometry)?);
        let mut surface = page.surface();
        if let (Some(text), Some(g)) = (&s.running_title, &header) {
            draw::margin_label(&mut surface, &font, &geo, text, g, false)?;
        }
        let first = &rows[offset];
        for row in &rows[offset..offset + count as usize] {
            let g = &shaped[row.paragraph];
            let p = &paragraphs[row.paragraph];
            let y = s.margin_y + (first.up + (row.baseline - first.baseline)) as f32 / 1000.;
            let start = g.position(row.glyphs.start);
            let inset = if p.centered {
                (geo.width.get() as u64 - (g.position(row.glyphs.end) - start)) as f32 / 2.
            } else {
                0.
            };
            let x = |i| s.margin_x + ((g.position(i) - start) as f32 + inset) * geo.scale;
            let mut a = row.glyphs.start;
            let text = |surface: &mut Surface<'_>, a, b| {
                if a < b {
                    surface.set_stroke(None);
                    surface.set_fill(Some(Fill::default()));
                    surface.draw_glyphs(
                        Point::from_xy(x(a), y),
                        &g.items[a..b],
                        font.clone(),
                        &p.text,
                        s.size,
                        false,
                    );
                }
            };
            for &(at, obj) in &p.objects[row.objects.clone()] {
                let slot = g.boundary(at).ok_or(Error::Geometry)?;
                text(&mut surface, a, slot);
                paint(&mut surface, obj.id, x(slot), y);
                a = slot + 1;
            }
            text(&mut surface, a, row.glyphs.end);
        }
        offset += count as usize;
        if s.folios {
            let folio = (index + 1).to_string();
            surface.set_stroke(None);
            draw::margin_label(
                &mut surface,
                &font,
                &geo,
                &folio,
                &shaper.label(&folio)?,
                true,
            )?;
        }
        surface.finish();
        page.finish();
    }
    pdf.finish().map_err(Error::Pdf)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn row(up: u64, down: u64) -> Row {
        Row {
            paragraph: 0,
            glyphs: 0..0,
            objects: 0..0,
            up,
            down,
            baseline: 0,
        }
    }

    fn n(value: u32) -> NonZeroU32 {
        NonZeroU32::new(value).unwrap()
    }

    #[test]
    fn clearance_is_local_and_resets_across_a_page_break() {
        let mut rows = [row(10, 10), row(11, 5), row(10, 5)];
        let layout = pages(&mut rows, &[n(1), n(2)], n(35), n(19), 2).unwrap();
        assert_eq!(rows.map(|r| r.baseline), [0, 23, 42]);
        assert_eq!(layout.lines, [1, 2]);
        assert_eq!(layout.squared_slack, 15 * 15);
    }

    #[test]
    fn measured_pages_preserve_the_two_line_rule() {
        let mut rows = [row(10, 5), row(10, 5), row(10, 5), row(10, 5)];
        let layout = pages(&mut rows, &[n(4)], n(53), n(19), 2).unwrap();
        assert_eq!(layout.lines, [2, 2]);
        assert!(pages(&mut rows[..3], &[n(3)], n(52), n(19), 2).is_err());
        assert!(pages(&mut rows[..1], &[n(1)], n(14), n(19), 2).is_err());
    }
}
