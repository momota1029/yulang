//! Place an AMS alignment as a group. Each pair of fields shares an axis.
//! A tag that needs its own line belongs to the same indivisible row.
use super::{ArticleSkip, Content, Geometry, Paragraph, Range, Row, runs::Shaped};

const PT: f32 = 72. / 72.27;

#[derive(Clone, PartialEq)]
pub(super) struct Fields {
    left: u32,
    right: u32,
    up: u32,
    down: u32,
    pairs: Option<Box<Pairs>>,
}

#[derive(Clone, PartialEq)]
struct Pairs {
    count: u32,
    minimum: u32,
    // The compact drawing has already paid for the minimum separation.
    // Each occupied pair has one subtree, relative to the same origin.
    boxes: Vec<(u32, usize)>,
}

impl Fields {
    fn layout(&self) -> Option<(u32, u32)> {
        self.pairs.as_ref().map(|p| (p.count, p.minimum))
    }
}

impl Paragraph {
    /// The alignment writer measures each field in thousandths of an em.
    /// No coordinates from a previous page or reference PDF are involved.
    pub fn article_fields(&mut self, data: &str) -> Result<(), &'static str> {
        let mut parts = data.split_ascii_whitespace();
        let mut number = || {
            parts
                .next()
                .and_then(|n| n.parse::<u32>().ok())
                .ok_or("invalid AMS alignment dimension")
        };
        let f = Fields {
            left: number()?,
            right: number()?,
            up: number()?,
            down: number()?,
            pairs: None,
        };
        let Some(Content::Object(obj)) = self.runs.first().map(|r| r.content) else {
            return Err("alignment fields without an equation");
        };
        if !self.display_math
            || self.article_fields.is_some()
            || self.runs.len() != 1
            || self.equation.is_some()
            || !self.multline.is_empty()
            || parts.next().is_some()
            || f.left.checked_add(f.right).is_none_or(|w| w > obj.width)
            || f.up > obj.up
            || f.down > obj.down
        {
            return Err("invalid AMS alignment fields");
        }
        self.article_fields = Some(Box::new(f));
        Ok(())
    }

    /// Bind occupied columns to disjoint parts of the measured display.
    /// The stream names columns only. Drawing IDs come from the box tree.
    pub fn article_pairs(
        &mut self,
        spec: &str,
        split: impl Fn(usize) -> Option<(usize, usize)>,
    ) -> Result<(), &'static str> {
        const INVALID: &str = "invalid AMS alignment pairs";
        let f = self.article_fields.as_mut().ok_or(INVALID)?;
        let Content::Object(obj) = self.runs.first().ok_or(INVALID)?.content else {
            return Err(INVALID);
        };
        let mut parts = spec.split_ascii_whitespace();
        let count = parts
            .next()
            .and_then(|s| s.parse::<u32>().ok())
            .ok_or(INVALID)?;
        let minimum = parts
            .next()
            .and_then(|s| s.parse::<u32>().ok())
            .ok_or(INVALID)?;
        if f.pairs.is_some()
            || count < 2
            || minimum == 0
            || minimum.checked_mul(count - 1).is_none_or(|w| w > obj.width)
        {
            return Err(INVALID);
        }
        let mut boxes = Vec::new();
        let mut root = obj.id;
        let mut end = count;
        let mut parts = parts.rev().peekable();
        while let Some(index) = parts.next() {
            let col = index.parse::<u32>().map_err(|_| INVALID)?;
            if col >= end {
                return Err(INVALID);
            }
            end = col;
            let id = if parts.peek().is_some() {
                let (prefix, last) = split(root).ok_or(INVALID)?;
                if prefix >= root || last >= root {
                    return Err(INVALID);
                }
                root = prefix;
                last
            } else {
                root
            };
            boxes.push((col, id));
        }
        boxes.reverse();
        if boxes.is_empty()
            || f.left < boxes[0].0 * minimum
            || f.right < (count - 1 - boxes.last().unwrap().0) * minimum
        {
            return Err(INVALID);
        }
        f.pairs = Some(Box::new(Pairs {
            count,
            minimum,
            boxes,
        }));
        Ok(())
    }

    pub(super) fn alignment_boxes(&self) -> Option<&[(u32, usize)]> {
        Some(&self.ams_fields()?.pairs.as_ref()?.boxes)
    }

    pub(super) fn ams_fields(&self) -> Option<&Fields> {
        let fields = self.article_fields.as_deref()?;
        let article = self.article_ink
            && matches!(
                self.article_skip,
                ArticleSkip::Alignment | ArticleSkip::AlignmentRow
            );
        let japanese = self.composition.enabled
            && (self.composition.ams_first || self.composition.ams_row)
            && (fields.pairs.is_some() || self.composition.align_tag_skip.is_some());
        if (article || japanese)
            && self.display_math
            && self.side_inset == 0
            && self.composition.side.is_none()
            && self.composition.column_width().is_none()
        {
            Some(fields)
        } else {
            None
        }
    }

    pub(super) fn tagged_equation(&self) -> bool {
        (self.article_ink && self.article_skip == ArticleSkip::Fixed
            || self.composition.single_tag_skip.is_some())
            && self.display_math
            && self.end_label.is_some()
            && self.multline.is_empty()
            && self.side_inset == 0
            && (self.composition.side.is_none()
                || self.composition.list_display()
                    && self.multicol.is_none()
                    && self.callouts.is_empty())
            && self.composition.column_width().is_none()
    }
}

// The math quad comes from cmsy8, cmsy9 or cmsy10. The quad is
// slightly wider than an em at the two smallest class sizes.
pub(super) fn quad(size: f32) -> f32 {
    match (size / PT).round() as u32 {
        8 => 1.063,
        9 => 1.028,
        _ => 1.,
    }
}

// TeX first tries to center the display, then to center it in
// the space left by the number. Only the tag moves to a new line
// if even the shrinkable math spaces couldn't make enough room.
fn single(p: &Paragraph, g: &mut Shaped, row: &mut Row, geo: &Geometry<'_>) {
    let Some((_, advance)) = &g.label else { return };
    let size = p.runs[0].size.unwrap_or(geo.settings.size);
    let tag = *advance as f32;
    // In a list, the row starts at the paragraph inset plus half the
    // space left in the item. Only the latter is available to the tag.
    let side = (p.composition.side.unwrap_or_default() / geo.scale).round();
    let center = row.inset - side;
    // A jsclasses display switches to narrow baselines. Its tag uses
    // the local Roman face, not the fullwidth Japanese body advance.
    let (em, pitch, line) = if let Some(skip) = p.composition.single_tag_skip {
        let em = p.composition.tag.map_or(size, |(_, em, _)| em);
        let pitch = p
            .line_pitch
            .map_or(geo.settings.leading, |n| n.get() as f32 / 1000.);
        (em, pitch, skip)
    } else {
        (geo.settings.size, geo.settings.leading, PT)
    };
    let (high, low) = p
        .tag_dimensions()
        .map_or((em * 0.75, em * 0.25), |(up, down)| {
            (up as f32 / 1000., down as f32 / 1000.)
        });
    if 2. * center < tag + size * quad(size) / geo.scale - 1. {
        let occupied = if p.left_label {
            row.up as f32 / 1000. + low
        } else {
            row.down as f32 / 1000. + high
        };
        let step = if occupied > pitch {
            occupied + line
        } else {
            pitch
        };
        g.tag_offset = if p.left_label { -step } else { step };
    } else if center < 2. * tag {
        let delta = if p.left_label { tag / 2. } else { -tag / 2. };
        row.inset += delta;
        for edge in &mut g.edges {
            *edge += delta * geo.scale / geo.settings.size;
        }
    }
    row.up = row.up.max(((high - g.tag_offset) * 1000.).round() as u64);
    row.down = row.down.max(((low + g.tag_offset) * 1000.).round() as u64);
}

pub(super) fn place(
    ps: &[Paragraph],
    shaped: &mut [Shaped],
    ranges: &[Range<usize>],
    rows: &mut [Row],
    geo: &Geometry<'_>,
) {
    let mut start = 0;
    while start < ps.len() {
        let Some(first) = ps[start].ams_fields() else {
            if ps[start].tagged_equation() {
                single(
                    &ps[start],
                    &mut shaped[start],
                    &mut rows[ranges[start].start],
                    geo,
                );
            }
            start += 1;
            continue;
        };
        let mut end = start + 1;
        while end < ps.len()
            && (ps[end].article_skip == ArticleSkip::AlignmentRow || ps[end].composition.ams_row)
            && ps[end]
                .ams_fields()
                .is_some_and(|f| f.layout() == first.layout())
        {
            end += 1;
        }
        // Untagged rows have no tag font or side set on their own.
        // They still belong to the common axis of this alignment.
        let tagged = (start..end).find(|&i| shaped[i].label.is_some());
        let pairs = first.pairs.as_deref();
        if tagged.is_none() && pairs.is_none() {
            start = end;
            continue;
        }
        let left = tagged.is_some_and(|i| ps[i].left_label);
        let row = |i: usize| &rows[ranges[i].start];
        let size = |i: usize| ps[i].runs[0].size.unwrap_or(geo.settings.size);
        // jsclasses switches to a narrow pitch inside a display.
        // A displaced number in align is a vtop with its own strut,
        // packed inside the alignment row rather than below it.
        let strut = |i: usize| {
            let em = size(i);
            if let Some(skip) = ps[i].composition.align_tag_skip {
                let pitch = ps[i]
                    .line_pitch
                    .map_or(geo.settings.leading, |n| n.get() as f32 / 1000.);
                let (high, low) = ps[i]
                    .tag_dimensions()
                    .map_or((0.75 * em, 0.25 * em), |(up, down)| {
                        (up as f32 / 1000., down as f32 / 1000.)
                    });
                (
                    pitch,
                    skip,
                    0.69 * em,
                    high.max(0.69 * em),
                    low.max(0.41 * em),
                )
            } else {
                let pitch = geo.settings.leading;
                let up = 0.7 * pitch - 1.5 * PT;
                (pitch, PT, up, up.max(0.75 * em), 0.3 * pitch + 0.5 * PT)
            }
        };
        let mut shift = 0f32;
        // The compact box has n-1 internal minima. Put the same amount
        // in both outer margins, then share the remainder n+1 ways.
        let gaps = pairs.map_or(0., |p| (p.count - 1) as f32);
        let minimum = pairs.map_or(0., |p| p.minimum as f32 * size(start) / 1000.);
        let mut extra = if pairs.is_some() {
            (2. * (row(start).inset * geo.scale - minimum) / (gaps + 2.)).max(0.)
        } else {
            0.
        };
        // Measuring the fields also records the maximum extent on the
        // tag side. amsmath resets it after shipping the first row.
        let extent = |i: usize| {
            let f = ps[i].ams_fields().unwrap();
            (if left { f.up } else { f.down }) as f32 * size(i) / 1000.
        };
        let peak = (start..end).map(extent).fold(0f32, f32::max);
        for i in (start..end).rev() {
            let f = ps[i].ams_fields().unwrap();
            let em = size(i);
            let g = &mut shaped[i];
            g.tag_offset = 0.;
            let Some((_, units)) = g.label.as_ref() else {
                continue;
            };
            let tag = *units as f32 * geo.scale;
            let pad = if left { f.left } else { f.right } as f32 * em / 1000.;
            let center = row(i).inset * geo.scale;
            let available = 2. * center + pad;
            // For an ordinary align, \calc@shift@align reserves two
            // \mintagsep gaps. Unused fields are part of the margin.
            if available < tag + em * quad(em) {
                let extent = if i == start { peak } else { extent(i) };
                let (pitch, skip, _, high, low) = strut(i);
                let occupied = extent + if left { low } else { high };
                let step = if ps[i].composition.align_tag_skip.is_some() && occupied <= pitch {
                    pitch
                } else {
                    pitch.max(occupied + skip)
                };
                g.tag_offset = if left { -step } else { step };
            } else {
                // Empty outer pairs contribute their gaps to the space
                // available for this tag. A close tag takes its width
                // from all remaining gaps before the group moves.
                let skipped = f.pairs.as_ref().map_or(0., |p| {
                    (if left {
                        p.boxes[0].0
                    } else {
                        p.count - 1 - p.boxes.last().unwrap().0
                    }) as f32
                });
                if center + pad + (skipped - gaps * 0.5) * extra < 2. * tag {
                    let room = available - tag - 2. * minimum;
                    extra = extra.min((room / (gaps - skipped + 2.)).max(0.));
                    shift = shift.max(0.5 * (tag - pad - skipped * extra));
                }
            }
        }
        for i in start..end {
            let r = &mut rows[ranges[i].start];
            let d = shaped[i].tag_offset;
            let em = size(i);
            if d != 0. {
                let f = ps[i].ams_fields().unwrap();
                let (_, _, ascent, high, low) = strut(i);
                let up = ascent.max(f.up as f32 * em / 1000.);
                r.up = (1000. * up.max(high - d)).round() as u64;
                r.down = r.down.max((1000. * (low + d)).round() as u64);
            }
            shaped[i].alignment_extra = extra;
            r.inset = (r.inset - 0.5 * gaps * extra / geo.scale).max(0.);
            let delta = (shift / geo.scale).min(r.inset);
            r.inset += if left { delta } else { -delta };
        }
        start = end;
    }
}
