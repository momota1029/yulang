//! Place an AMS alignment as a group. The equality signs keep one axis.
//! A tag that needs its own line belongs to the same indivisible row.
use super::{ArticleSkip, Content, Geometry, Paragraph, Range, Row, runs::Shaped};

const PT: f32 = 72. / 72.27;

#[derive(Clone, Copy, PartialEq)]
pub(super) struct Fields {
    left: u32,
    right: u32,
    up: u32,
    down: u32,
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
        };
        let Some(Content::Object(obj)) = self.runs.first().map(|r| r.content) else {
            return Err("alignment fields without an equation");
        };
        if !self.article_ink
            || !self.display_math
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

    pub(super) fn ams_fields(&self) -> Option<&Fields> {
        if self.article_ink
            && self.display_math
            && self.side_inset == 0
            && self.composition.side.is_none()
            && self.composition.column_width().is_none()
            && matches!(
                self.article_skip,
                ArticleSkip::Alignment | ArticleSkip::AlignmentRow
            )
        {
            self.article_fields.as_deref()
        } else {
            None
        }
    }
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
        if ps[start].ams_fields().is_none() {
            start += 1;
            continue;
        }
        let mut end = start + 1;
        while end < ps.len()
            && ps[end].article_skip == ArticleSkip::AlignmentRow
            && ps[end].ams_fields().is_some()
        {
            end += 1;
        }
        // Untagged rows have no tag font or side set on their own.
        // They still belong to the common axis of this alignment.
        let Some(tagged) = (start..end).find(|&i| shaped[i].label.is_some()) else {
            start = end;
            continue;
        };
        let left = ps[tagged].left_label;
        let row = |i: usize| &rows[ranges[i].start];
        let size = |i: usize| ps[i].runs[0].size.unwrap_or(geo.settings.size);
        let pitch = geo.settings.leading;
        let mut shift = 0f32;
        // Measuring the fields also records the maximum extent on the
        // tag side. amsmath resets it after shipping the first row.
        let extent = |i: usize| {
            let f = ps[i].ams_fields().unwrap();
            (if left { f.up } else { f.down }) as f32 * size(i) / 1000.
        };
        let peak = (start..end).map(extent).fold(0f32, f32::max);
        for i in start..end {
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
            if available < tag + em {
                let extent = if i == start { peak } else { extent(i) };
                let high = (0.7 * pitch - 1.5 * PT).max(0.75 * em);
                let low = 0.3 * pitch + 0.5 * PT;
                g.tag_offset = if left {
                    -pitch.max(extent + low + PT)
                } else {
                    pitch.max(extent + high + PT)
                };
            } else if center + pad < 2. * tag {
                shift = shift.max(0.5 * (tag - pad).max(0.));
            }
        }
        for i in start..end {
            let r = &mut rows[ranges[i].start];
            let d = shaped[i].tag_offset;
            let em = size(i);
            if d != 0. {
                let f = ps[i].ams_fields().unwrap();
                let up = (0.7 * pitch - 1.5 * PT).max(f.up as f32 * em / 1000.);
                let high = (0.7 * pitch - 1.5 * PT).max(0.75 * em);
                let low = 0.3 * pitch + 0.5 * PT;
                r.up = (1000. * up.max(high - d)).round() as u64;
                r.down = r.down.max((1000. * (low + d)).round() as u64);
            }
            let delta = (shift / geo.scale).min(r.inset);
            r.inset += if left { delta } else { -delta };
        }
        start = end;
    }
}
