//! Balanced columns inside a document. Measure individual lines first,
//! then carry each spread through the normal page breaker as a single
//! box. Keep the original row order for selection, links and source maps.
use super::{Error, Paragraph, Row, book::Book, cuts, japanese::parallel::Position, runs::Shaped};

#[derive(Clone, Copy, PartialEq)]
pub(super) struct Column {
    id: usize,
    count: usize,
    step: f32,
    forced: bool,
}

struct Section {
    first: usize,
    end: usize,
    count: usize,
    gap: f32,
    breaks: Vec<usize>,
}

#[derive(Default)]
pub struct Groups {
    sections: Vec<Section>,
    open: bool,
}

pub fn dimensions(text: &str) -> Result<(usize, f32), &'static str> {
    let mut args = text.split_ascii_whitespace();
    let count = args
        .next()
        .and_then(|s| s.parse().ok())
        .filter(|n| (2..=10).contains(n))
        .ok_or("expected 2 to 10 columns")?;
    let gap = args
        .next()
        .and_then(|s| s.parse().ok())
        .filter(|n| (0.0..=256.0).contains(n))
        .ok_or("invalid column gap")?;
    if args.next().is_some() {
        return Err("extra column arguments");
    }
    Ok((count, gap))
}

impl Groups {
    pub fn record(&mut self, at: usize, spec: &str) -> Result<(), &'static str> {
        if let Some(args) = spec.strip_prefix("begin ") {
            if self.open {
                return Err("nested multicolumn sections");
            }
            let (count, gap) = dimensions(args)?;
            self.sections.push(Section {
                first: at,
                end: at,
                count,
                gap,
                breaks: vec![],
            });
            self.open = true;
            return Ok(());
        }
        let section = self
            .sections
            .last_mut()
            .filter(|_| self.open)
            .ok_or("missing multicolumn section")?;
        match spec {
            "break" => section.breaks.push(at),
            "end" => {
                section.end = at;
                self.open = false;
            }
            _ => return Err("invalid multicolumn marker"),
        }
        Ok(())
    }
    pub fn apply(self, ps: &mut [Paragraph], book: Option<&Book>) -> Result<(), &'static str> {
        if self.open {
            return Err("unclosed multicolumn section");
        }
        for section in self.sections {
            let measure = book.ok_or("columns require a page")?.width() as f32;
            let step = (measure + section.gap) / section.count as f32;
            let width = step - section.gap;
            if width < 8. {
                return Err("columns are too narrow");
            }
            let part = ps
                .get_mut(section.first..section.end)
                .ok_or("invalid column range")?;
            for (i, p) in part.iter_mut().enumerate() {
                if p.slide.is_some() || p.composition.pane_width().is_some() || p.multicol.is_some()
                {
                    return Err("column section requires a full text block");
                }
                p.composition.local_width(width);
                p.multicol = Some(Column {
                    id: section.first,
                    count: section.count,
                    step,
                    forced: section.breaks.binary_search(&(section.first + i)).is_ok(),
                });
            }
        }
        Ok(())
    }
}

// Pack the longest prefix that fits below a candidate height. A forced
// break applies only to the first row of the paragraph following it.
fn pack(rows: &[Row], ps: &[Paragraph], n: usize, height: u64, ends: &mut Vec<usize>) -> usize {
    ends.clear();
    let mut first = 0;
    while first < rows.len() && ends.len() < n {
        let start = &rows[first];
        let mut end = first;
        for (i, r) in rows.iter().enumerate().skip(first) {
            if i > first
                && rows[i - 1].paragraph != r.paragraph
                && ps[r.paragraph].multicol.is_some_and(|c| c.forced)
            {
                break;
            }
            let used = start.up + r.baseline.saturating_sub(start.baseline) + r.down;
            if used > height {
                break;
            }
            if !rows.get(i + 1).is_some_and(|v| v.locked) {
                end = i + 1;
            }
        }
        if first == end {
            break;
        }
        ends.push(end);
        first = end;
    }
    first
}

fn distribute(rows: &mut [Row], ps: &[Paragraph], c: Column, capacity: u64) -> Result<(), Error> {
    let mut ends = Vec::with_capacity(c.count);
    let mut rest = rows;
    while !rest.is_empty() {
        let len = pack(rest, ps, c.count, capacity, &mut ends);
        if len == 0 {
            return Err(super::typeset::Error::NoPagination.into());
        }
        let (spread, tail) = rest.split_at_mut(len);
        // Intermediate sheets use the full height. The last sheet uses
        // the smallest height at which its measured lines still fit.
        if tail.is_empty() {
            let (mut lo, mut hi) = (0, capacity);
            while lo < hi {
                let mid = (lo + hi) / 2;
                if pack(spread, ps, c.count, mid, &mut ends) == len {
                    hi = mid;
                } else {
                    lo = mid + 1;
                }
            }
            pack(spread, ps, c.count, hi, &mut ends);
        }
        let rise = std::iter::once(0)
            .chain(ends.iter().copied().take(ends.len() - 1))
            .map(|i| spread[i].up)
            .max()
            .unwrap();
        let mut first = 0;
        let mut depth = 0;
        for (column, &end) in ends.iter().enumerate() {
            let top = spread[first].baseline;
            for (i, r) in spread.iter_mut().enumerate().take(end).skip(first) {
                let dy = r.baseline.saturating_sub(top);
                depth = depth.max(dy + r.down);
                let t = r.table.get_or_insert_with(Default::default);
                t.parallel = Some(Position {
                    dx: c.step * column as f32,
                    dy: dy as i64,
                    relative: dy as i64,
                    up: r.up,
                    down: r.down,
                    centered: false,
                    rules: vec![],
                });
                t.continuation = i > 0;
                t.first = i == 0;
                r.locked = i > 0;
                r.baseline = 0;
            }
            first = end;
        }
        for r in spread {
            r.up = rise;
            r.down = depth;
        }
        rest = tail;
    }
    Ok(())
}

pub(super) fn compose(
    rows: &mut [Row],
    ps: &[Paragraph],
    shaped: &[Shaped],
    metrics: cuts::Metrics,
    book: &Book,
) -> Result<(), Error> {
    let capacity = u64::from(metrics.height.get());
    let mut pos = 0;
    while pos < rows.len() {
        let Some(c) = ps[rows[pos].paragraph].multicol else {
            pos += 1;
            continue;
        };
        let mut stop = pos + 1;
        while stop < rows.len()
            && ps[rows[stop].paragraph]
                .multicol
                .is_some_and(|other| other.id == c.id)
        {
            if rows[stop - 1].paragraph != rows[stop].paragraph
                && ps[rows[stop].paragraph].composition.starts_page()
            {
                break;
            }
            stop += 1;
        }
        let region = &mut rows[pos..stop];
        if region.iter().any(|r| r.table.is_some()) {
            return Err(Error::Furniture("table inside balanced columns".into()));
        }
        region[0].baseline = 0;
        if let Some(js) = &book.composition {
            js.chain(region, ps, shaped, capacity, false)?;
        } else {
            cuts::chain(region, metrics.height, metrics.leading, metrics.gap)?;
        }
        distribute(region, ps, c, capacity)?;
        pos = stop;
    }
    Ok(())
}
