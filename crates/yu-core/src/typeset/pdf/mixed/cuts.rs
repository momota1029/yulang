//! Optional bottom material belongs to one body line. Prefix sums keep
//! the cost of testing a page independent of the number of attachments.
use super::{Error, NonZeroU32, Paragraph, Row, pagination, runs::Shaped, typeset};
use std::ops::Range;

pub(super) struct Metrics {
    pub height: NonZeroU32,
    pub leading: NonZeroU32,
    pub gap: u32,
}

pub(super) fn place(
    paragraphs: &[Paragraph],
    shaped: &[Shaped],
    ranges: &[Range<usize>],
    rows: &mut Vec<Row>,
    lengths: &[NonZeroU32],
    metrics: Metrics,
) -> Result<pagination::Layout, Error> {
    let Metrics {
        height,
        leading,
        gap,
    } = metrics;
    let body = lengths.len();
    if body == 0 || paragraphs[body - 1].keep_next {
        return Err(typeset::Error::NoPagination.into());
    }
    for i in 1..body {
        rows[ranges[i].start].locked = paragraphs[i - 1].keep_next;
    }
    if body == paragraphs.len() {
        return pages(rows, lengths, height, leading, gap);
    }
    let n = ranges[body].start;
    let mut attached = vec![Vec::new(); n];
    for i in body..paragraphs.len() {
        let (parent, byte) = paragraphs[i].bottom_at.ok_or(Error::Geometry)?;
        if parent >= body {
            return Err(Error::Geometry);
        }
        let glyph = shaped[parent]
            .glyphs
            .boundary(byte)
            .ok_or(Error::Geometry)?;
        let area = ranges[parent].clone();
        let r = area.start + rows[area].partition_point(|r| r.glyphs.end <= glyph);
        if r >= ranges[parent].end || !rows[r].glyphs.contains(&glyph) {
            return Err(Error::Furniture(
                "bottom material has no visible anchor".into(),
            ));
        }
        let prior = rows[r].extra;
        let part = &mut rows[ranges[i].clone()];
        chain(part, height, leading, gap)?;
        let first = &part[0];
        let last = part.last().ok_or(Error::Geometry)?;
        let space = first.before.max(u64::from(gap));
        let extent = space + first.up + last.baseline + last.down;
        let shift = prior + space + first.up;
        rows[r].extra = rows[r].extra.checked_add(extent).ok_or(Error::Overflow)?;
        attached[r].push((i, shift));
    }
    let mut layout = pages(&mut rows[..n], lengths, height, leading, gap)?;
    let mut out = Vec::with_capacity(rows.len());
    let mut a = 0;
    for count in &mut layout.lines {
        let b = a + *count as usize;
        out.extend_from_slice(&rows[a..b]);
        let base = rows[a].baseline;
        let top = u64::from(height.get()) - rows[a].up - (rows[b - 1].extra - prefix(rows, a));
        for (r, notes) in attached.iter().enumerate().take(b).skip(a) {
            let offset = top + (prefix(rows, r) - prefix(rows, a));
            for &(i, shift) in notes {
                for line in &rows[ranges[i].clone()] {
                    let mut line = line.clone();
                    line.baseline += base + offset + shift;
                    out.push(line);
                    *count = count.checked_add(1).ok_or(Error::Overflow)?;
                }
            }
        }
        a = b;
    }
    *rows = out;
    Ok(layout)
}

fn prefix(rows: &[Row], i: usize) -> u64 {
    if i == 0 { 0 } else { rows[i - 1].extra }
}

fn chain(rows: &mut [Row], height: NonZeroU32, leading: NonZeroU32, gap: u32) -> Result<(), Error> {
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
    Ok(())
}

pub(super) fn pages(
    rows: &mut [Row],
    lengths: &[NonZeroU32],
    height: NonZeroU32,
    leading: NonZeroU32,
    gap: u32,
) -> Result<pagination::Layout, Error> {
    chain(rows, height, leading, gap)?;
    let mut total = 0u64;
    for row in rows.iter_mut() {
        total = total.checked_add(row.extra).ok_or(Error::Overflow)?;
        row.extra = total;
    }
    // Each page starts a fresh baseline chain. Subtraction cancels the
    // distance across the cut, including any clearance for tall boxes.
    let used = |i: usize, j: usize| {
        let a = &rows[i];
        let b = &rows[j - 1];
        if a.locked || (j < rows.len() && rows[j].locked) {
            return u64::MAX;
        }
        a.up + (b.baseline - a.baseline) + b.down + (b.extra - prefix(rows, i))
    };
    let max_rows = (height.get() / leading).saturating_add(1);
    pagination::paginate_by(height, lengths, rows.len(), max_rows, used)
        .map_err(typeset::Error::Resource)?
        .ok_or(typeset::Error::NoPagination.into())
}
