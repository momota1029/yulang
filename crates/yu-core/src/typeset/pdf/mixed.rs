//! Staged paragraph layout with indivisible, premeasured inline objects.
//! Heights are in thousandths of a point. Horizontal positions stay in
//! body-font units, just as in the fixed-leading renderer.
use super::{Error, Geometry, Glyphs, Settings, Shaper, draw, spacing};
use crate::{pagination, typeset};
use krilla::{
    Data,
    annotation::{Annotation, LinkAnnotation, Target},
    destination::{Destination, XyzDestination},
    geom::{Point, Rect},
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

mod runs;
use runs::{Run, prepare};

/// Select the em for quarter spacing when the two sides have different sizes.
#[derive(Default, Clone, Copy)]
pub enum QuarterEm {
    #[default]
    Body,
    Math,
    Base,
}

/// Spacing policy for a single paragraph, supplied by the layout program.
#[derive(Default, Clone, Copy)]
pub struct Spacing {
    pub quarter: QuarterEm,
    pub separate_sizes: bool,
}

#[derive(Default, Clone, Copy, PartialEq)]
pub enum Alignment {
    #[default]
    Justify,
    Left,
    Center,
    Right,
}

/// Horizontal inset of the first line and extra vertical space before
/// the paragraph (both in points). No extra space crosses a page break.
#[derive(Default, Clone, Copy)]
pub struct Block {
    pub align: Alignment,
    pub indent: u32,
    pub before: u32,
}

#[derive(Default)]
pub struct Paragraph {
    text: String,
    runs: Vec<Run>,
    colors: Vec<(usize, [u8; 3])>,
    references: Vec<(Range<usize>, usize)>,
    /// Right-aligned text for a single display, in the base text face.
    pub end_label: Option<String>,
    pub block: Block,
    pub spacing: Spacing,
}

impl Paragraph {
    /// Change paint without introducing a font boundary. Resolve byte
    /// offsets against the completed glyph clusters in prepare.
    pub fn set_ink(&mut self, color: [u8; 3]) {
        let at = self.text.len();
        if self.colors.last().is_some_and(|(byte, _)| *byte == at) {
            self.colors.pop();
        }
        if self.colors.last().map_or([0; 3], |&(_, c)| c) != color {
            self.colors.push((at, color));
        }
    }

    /// Byte offset in the paragraph, counting each object as U+FFFC.
    pub fn byte_len(&self) -> usize {
        self.text.len()
    }

    pub fn text(&mut self, text: &str) {
        self.styled_text(text, 0, None);
    }

    /// A zero-based body font and optional size in points. Coalesce adjacent
    /// identical styles so an embedding alone never prevents a ligature.
    pub fn styled_text(&mut self, text: &str, face: usize, size: Option<f32>) {
        if text.is_empty() {
            return;
        }
        if !self
            .runs
            .last()
            .is_some_and(|r| r.object.is_none() && r.face == face && r.size == size)
        {
            self.runs.push(Run {
                start: self.text.len(),
                face,
                size,
                object: None,
            });
        }
        self.text.push_str(text);
    }

    /// Typeset ordinary text with an internal link to a zero-based paragraph.
    pub fn reference(&mut self, text: &str, face: usize, size: Option<f32>, target: usize) {
        let start = self.text.len();
        self.styled_text(text, face, size);
        self.references.push((start..self.text.len(), target));
    }

    pub fn object(&mut self, object: Object) {
        self.styled_object(object, None);
    }

    pub fn styled_object(&mut self, object: Object, size: Option<f32>) {
        self.runs.push(Run {
            start: self.text.len(),
            face: 0,
            size,
            object: Some(object),
        });
        self.text.push('\u{fffc}');
    }

    pub fn display(object: Object) -> Self {
        Self::styled_display(object, None)
    }

    pub fn styled_display(object: Object, size: Option<f32>) -> Self {
        let mut p = Self {
            block: Block {
                align: Alignment::Center,
                ..Block::default()
            },
            ..Self::default()
        };
        p.styled_object(object, size);
        p
    }
}

struct Row {
    paragraph: usize,
    glyphs: Range<usize>,
    up: u64,
    down: u64,
    baseline: u64,
    before: u64,
    inset: f32,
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
            row.baseline = prev
                .baseline
                .checked_add(step)
                .and_then(|v| v.checked_add(row.before))
                .ok_or(Error::Overflow)?;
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
    render_with_fonts(
        paragraphs,
        vec![font],
        s,
        min_gap,
        max_pieces,
        |surface, id, x, y, _| paint(surface, id, x, y),
    )
}

/// Use each run's body font and size for measurement and drawing. The
/// object painter receives its local em size in points as the last argument.
pub fn render_with_fonts(
    paragraphs: &[Paragraph],
    bodies: Vec<Vec<u8>>,
    s: &Settings,
    min_gap: f32,
    max_pieces: usize,
    mut paint: impl FnMut(&mut Surface<'_>, usize, f32, f32, f32),
) -> Result<Vec<u8>, Error> {
    render_with_ink(
        paragraphs,
        bodies,
        s,
        min_gap,
        max_pieces,
        |surface, id, x, y, size, _| paint(surface, id, x, y, size),
    )
}

/// The painter receives the local em in points and the same RGB ink as
/// adjacent text. The callback paints the object, including rules.
pub fn render_with_ink(
    paragraphs: &[Paragraph],
    bodies: Vec<Vec<u8>>,
    s: &Settings,
    min_gap: f32,
    max_pieces: usize,
    paint: impl FnMut(&mut Surface<'_>, usize, f32, f32, f32, [u8; 3]),
) -> Result<Vec<u8>, Error> {
    render_observed(paragraphs, bodies, s, min_gap, max_pieces, paint, None)
}

/// Observe the final advance rectangles in drawing order. The label
/// (if present) shares the source of its display object. Discard all
/// observations on error.
pub fn render_observed(
    paragraphs: &[Paragraph],
    bodies: Vec<Vec<u8>>,
    s: &Settings,
    min_gap: f32,
    max_pieces: usize,
    mut paint: impl FnMut(&mut Surface<'_>, usize, f32, f32, f32, [u8; 3]),
    mut observe: Option<&mut dyn FnMut(super::Placement)>,
) -> Result<Vec<u8>, Error> {
    if paragraphs.is_empty() {
        return Err(Error::Empty);
    }
    if !s.japanese || s.joint || s.manuscript.is_some() || !min_gap.is_finite() || min_gap < 0. {
        return Err(Error::Geometry);
    }
    let data: Vec<Data> = bodies.into_iter().map(Data::from).collect();
    let fonts = data
        .iter()
        .map(|d| Font::new(d.clone(), 0).ok_or(Error::Font))
        .collect::<Result<Vec<_>, _>>()?;
    let font = fonts.first().ok_or(Error::Font)?;
    let mut shapers = data
        .iter()
        .map(|d| Shaper::new(d.as_ref()))
        .collect::<Result<Vec<_>, _>>()?;
    let geo = Geometry::new(s, &shapers[0])?;
    let mut rows = Vec::new();
    let mut lengths = Vec::new();
    let mut shaped = Vec::new();
    let mut budget = max_pieces;
    for (i, p) in paragraphs.iter().enumerate() {
        let (g, len) = prepare(p, i, &mut shapers, &geo, &mut budget, &mut rows)?;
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
    // Page cuts have settled. Record the top of each destination once,
    // using the same baseline chain as the drawing pass.
    let mut destinations = vec![None; paragraphs.len()];
    let mut first = 0;
    for (index, &count) in layout.lines.iter().enumerate() {
        for row in &rows[first..first + count as usize] {
            let top = rows[first].up + (row.baseline - rows[first].baseline) - row.up;
            destinations[row.paragraph].get_or_insert((
                index,
                Point::from_xy(s.margin_x, s.margin_y + top as f32 / 1000.),
            ));
        }
        first += count as usize;
    }
    let mut pdf = krilla::Document::new();
    let mut offset = 0;
    let header = s
        .running_title
        .as_deref()
        .map(|t| shapers[0].label(t))
        .transpose()?;
    for (index, count) in layout.lines.into_iter().enumerate() {
        let mut page =
            pdf.start_page_with(PageSettings::from_wh(s.width, s.height).ok_or(Error::Geometry)?);
        let mut annotations = Vec::<Annotation>::new();
        let mut surface = page.surface();
        if let (Some(text), Some(g)) = (&s.running_title, &header) {
            draw::margin_label(&mut surface, font, &geo, text, g, false)?;
        }
        let first = &rows[offset];
        for (line, row) in rows[offset..offset + count as usize].iter().enumerate() {
            let runs = &shaped[row.paragraph];
            let g = &runs.glyphs;
            let p = &paragraphs[row.paragraph];
            let y = s.margin_y + (first.up + (row.baseline - first.baseline)) as f32 / 1000.;
            let start = g.position(row.glyphs.start);
            let inset = row.inset;
            let x = |i| s.margin_x + ((g.position(i) - start) as f32 + inset) * geo.scale;
            if let Some(report) = observe.as_deref_mut() {
                let mut cluster = |bytes, left, right| {
                    report(super::Placement {
                        paragraph: row.paragraph,
                        bytes,
                        page: index,
                        row: line,
                        left,
                        right,
                        top: y - row.up as f32 / 1000.,
                        bottom: y + row.down as f32 / 1000.,
                    })
                };
                let mut i = row.glyphs.start;
                while i < row.glyphs.end {
                    let bytes = &g.items[i].text_range;
                    let mut end = i + 1;
                    while end < row.glyphs.end && g.items[end].text_range == *bytes {
                        end += 1;
                    }
                    if g.position(end) > g.position(i) {
                        cluster(bytes.clone(), x(i), x(end));
                    }
                    i = end;
                }
                if let Some((_, width)) = &runs.label {
                    let left = s.margin_x + (geo.width.get() as u64 - width) as f32 * geo.scale;
                    cluster(
                        0..p.byte_len(),
                        left,
                        s.margin_x + geo.width.get() as f32 * geo.scale,
                    );
                }
            }
            let skip = runs
                .links
                .partition_point(|(range, _)| range.end <= row.glyphs.start);
            for (range, target) in &runs.links[skip..] {
                if range.start >= row.glyphs.end {
                    break;
                }
                let left = x(range.start.max(row.glyphs.start));
                let right = x(range.end.min(row.glyphs.end));
                let rect = Rect::from_xywh(
                    left,
                    y - row.up as f32 / 1000.,
                    right - left,
                    (row.up + row.down) as f32 / 1000.,
                )
                .ok_or(Error::Geometry)?;
                let (page, point) = destinations
                    .get(*target)
                    .copied()
                    .flatten()
                    .ok_or(Error::Geometry)?;
                let dest = Destination::Xyz(XyzDestination::new(page, point));
                annotations.push(LinkAnnotation::new(rect, Target::Destination(dest)).into());
            }
            if let (Some(label), Some((items, width))) = (&p.end_label, &runs.label) {
                surface.set_stroke(None);
                surface.set_fill(Some(Fill::default()));
                let left = s.margin_x + (geo.width.get() as u64 - width) as f32 * geo.scale;
                surface.draw_glyphs(
                    Point::from_xy(left, y),
                    items,
                    font.clone(),
                    label,
                    s.size,
                    false,
                );
            }
            let mut a = row.glyphs.start;
            let mut stop = runs.colors.partition_point(|&(i, _)| i < a);
            while a < row.glyphs.end {
                while runs.colors.get(stop).is_some_and(|&(i, _)| i <= a) {
                    stop += 1;
                }
                let color = runs.colors[..stop].last().map_or([0; 3], |&(_, c)| c);
                let k = runs.owners[a];
                let run = p.runs[k];
                let size = run.size.unwrap_or(s.size);
                if let Some(obj) = run.object {
                    paint(&mut surface, obj.id, x(a), y, size, color);
                    a += 1;
                } else {
                    let mut b = a + 1;
                    let end = runs
                        .colors
                        .get(stop)
                        .map_or(row.glyphs.end, |&(i, _)| i.min(row.glyphs.end));
                    while b < end && runs.owners[b] == k {
                        b += 1;
                    }
                    surface.set_stroke(None);
                    if color == [0; 3] {
                        surface.set_fill(Some(Fill::default()));
                    } else {
                        draw::color(&mut surface, color);
                    }
                    surface.draw_glyphs(
                        Point::from_xy(x(a), y),
                        &g.items[a..b],
                        fonts[run.face].clone(),
                        &p.text,
                        size,
                        false,
                    );
                    a = b;
                }
            }
        }
        offset += count as usize;
        if s.folios {
            let folio = (index + 1).to_string();
            surface.set_stroke(None);
            draw::margin_label(
                &mut surface,
                font,
                &geo,
                &folio,
                &shapers[0].label(&folio)?,
                true,
            )?;
        }
        surface.finish();
        for a in annotations {
            page.add_annotation(a);
        }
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
            up,
            down,
            baseline: 0,
            before: 0,
            inset: 0.,
        }
    }

    fn n(value: u32) -> NonZeroU32 {
        NonZeroU32::new(value).unwrap()
    }

    #[test]
    fn paragraph_space_counts_only_on_the_same_page() {
        let mut rows = [row(10, 5), row(10, 5)];
        rows[0].before = 100;
        rows[1].before = 8;
        let lengths = [n(1), n(1)];
        let fit = pages(&mut rows, &lengths, n(42), n(19), 2).unwrap();
        assert_eq!(fit.lines, [2]);
        assert_eq!(fit.squared_slack, 0);
        let cut = pages(&mut rows, &lengths, n(41), n(19), 2).unwrap();
        assert_eq!(cut.lines, [1, 1]);
        assert_eq!(cut.squared_slack, 2 * 26 * 26);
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
