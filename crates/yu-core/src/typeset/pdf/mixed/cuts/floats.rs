//! A float which cannot stay at its call site may occupy the top of
//! the next page. The intervening lines still belong to the text and
//! can fill the first page. Move placed rows, never source paragraphs.
use super::{
    Error, Metrics, NonZeroU32, PageStyle, Paragraph, Row, ams::Skips, chain, pagination, prefix,
    tex,
};

use super::super::{book::FloatSettings, japanese::TopPlacement, tex_pitch};
use std::ops::Range;

struct Shift {
    // Source ranges in call order and the first row on the new page.
    boxes: Vec<Range<usize>>,
    top: usize,
}

impl Shift {
    fn place<T>(&self, rows: &mut [T]) {
        // Pack the boxes together at the first call without changing
        // the relative order of any intervening lines of body text.
        let first = self.boxes[0].start;
        let mut end = first;
        for span in &self.boxes {
            rows[end..span.end].rotate_right(span.len());
            end += span.len();
        }
        let count = end - first;
        if self.top < first {
            rows[self.top..end].rotate_right(count);
        } else {
            rows[first..self.top + count].rotate_left(count);
        }
    }
}

type Gap = (u64, Option<NonZeroU32>);

pub(super) fn gaps(rows: &[Row]) -> Vec<Gap> {
    rows.iter().map(|r| (r.before, r.pitch)).collect()
}

pub(super) struct Plan {
    pub original: Vec<Gap>,
    pub displays: Vec<u8>,
    pub class_pitch: u64,
    pub metrics: Metrics,
    pub lengths: FloatSettings,
}

const AMS: PageStyle = PageStyle::AmsArticle;

impl Plan {
    fn measure(
        &self,
        rows: &mut [Row],
        ps: &[Paragraph],
        goals: super::Goals,
    ) -> Result<Skips, Error> {
        let m = self.metrics;
        rows[0].baseline = 0;
        let glue = Skips::measure(
            ps,
            rows,
            m.leading,
            self.class_pitch,
            &self.displays,
            self.lengths,
            goals,
        );
        chain(rows, m.height, m.leading, m.gap)?;
        Ok(glue)
    }

    // Try the previous sheet without the float. Use the ordinary
    // penalties and the actual glue where the two runs of text meet.
    fn carry(
        &self,
        rows: &[Row],
        ps: &[Paragraph],
        start: usize,
        boxes: &[Range<usize>],
        stop: usize,
    ) -> Option<usize> {
        let mut probe = Vec::with_capacity(stop - start);
        let notes = prefix(rows, start);
        for i in start..stop {
            if boxes.iter().any(|span| span.contains(&i)) {
                continue;
            }
            let mut r = rows[i].clone();
            (r.before, r.pitch) = self.original[i];
            r.extra -= notes;
            r.note_rule.0 = r.note_rule.0.saturating_sub(start as u32);
            probe.push(r);
        }
        let glue = self.measure(&mut probe, ps, Default::default()).ok()?;
        let layout = tex::paginate(
            &probe,
            ps,
            self.metrics.height.get().into(),
            AMS,
            &[],
            &[],
            &glue,
        )?;
        (*layout.lines.first()? as usize).checked_sub(boxes[0].start - start)
    }

    fn candidate(
        &self,
        rows: &[Row],
        ps: &[Paragraph],
        requests: &[(usize, u64)],
        start: usize,
        page: Range<usize>,
        limit: usize,
    ) -> Option<Shift> {
        let at = page.start;
        // A forced page start, reservation, footnote anchor or repeated
        // table header owns a row index. Do not move it, or let a second
        // box overtake the first.
        let fixed = |i: usize| {
            let r = &rows[i];
            r.extra != prefix(rows, at)
                || r.top_float
                || ps[r.paragraph].composition.starts_page()
                || r.table.as_ref().is_some_and(|c| c.repeat.is_some())
                || requests.binary_search_by_key(&i, |v| v.0).is_ok()
        };
        let begins = |i: usize| {
            ps[rows[i].paragraph].composition.float_start
                && (i == 0 || rows[i - 1].paragraph != rows[i].paragraph)
        };
        let site = page.clone().find(|&i| begins(i))?;
        let placement = ps[rows[site].paragraph].composition.float_top?;
        if site != at
            && (placement != TopPlacement::Preferred
                || rows[site].locked
                || (at..site).any(|i| fixed(i) || ps[rows[i].paragraph].article_title))
        {
            return None;
        }
        // No preceding page to carry text to. An initial [htbp] box
        // stays in the text column and still uses \intextsep.
        if at == 0 && site == at && placement == TopPlacement::IfNeeded {
            return None;
        }
        // amsart allows up to four top floats on 97% of the page.
        // A second top-only call can follow text that still fits on
        // the preceding sheet. Probe it there before joining the boxes.
        let mut boxes = Vec::new();
        let mut first = site;
        let mut extent = 0;
        loop {
            let stop = (first..limit)
                .find(|&i| fixed(i) || i != first && begins(i))
                .unwrap_or(limit);
            let last = (first..stop).find(|&i| {
                let p = rows[i].paragraph;
                ps[p].composition.float_end && rows.get(i + 1).is_none_or(|r| r.paragraph != p)
            })?;
            let after = last + 1;
            if first != site {
                extent += tex_pitch(u64::from(self.lengths.between.unwrap_or(12_000)));
            }
            extent +=
                rows[first].up + (rows[last].baseline - rows[first].baseline) + rows[last].down;
            if after > page.end
                || extent * 100 > u64::from(self.metrics.height.get()) * 97
                || rows[first + 1..after].iter().any(|r| !r.locked)
            {
                return None;
            }
            boxes.push(first..after);
            let deferred = site == at && at != 0;
            let (top, cut) = if deferred {
                let n = self.carry(rows, ps, start, &boxes, stop)?;
                let cut = at + n + boxes.iter().map(Range::len).sum::<usize>();
                // A new penalty can move the best break back into
                // the text between the calls. Do not split that text
                // around a group of floats.
                if cut < after {
                    return None;
                }
                (at + n, cut)
            } else {
                (at, after)
            };
            if boxes.len() < 4
                && cut == stop
                && stop < page.end
                && !fixed(stop)
                && begins(stop)
                && ps[rows[stop].paragraph].composition.float_top == Some(TopPlacement::Preferred)
            {
                first = stop;
                continue;
            }
            // A top-only box at the start of the document needs no
            // permutation. A lock on the following row remains valid.
            if site == at
                && (cut >= rows.len()
                    || (deferred && rows[cut].locked)
                    || begins(cut)
                    || ps[rows[cut].paragraph].composition.starts_page())
            {
                return None;
            }
            return Some(Shift { boxes, top });
        }
    }

    pub(super) fn defer(
        mut self,
        rows: &mut [Row],
        ps: &[Paragraph],
        starts: &[usize],
        requests: &[(usize, u64)],
        glue: &mut Skips,
        layout: &mut pagination::Layout,
    ) -> Result<(), Error> {
        let height = u64::from(self.metrics.height.get());
        let mut boundaries = starts.to_vec();
        let mut page = 0;
        let mut start = 0;
        let mut at = 0;
        #[cfg(feature = "layout-trace")]
        super::super::layout_trace::accepted();
        // Revisit the break plan only after a move, and bound the cost
        // even on a manuscript with a float on every sheet.
        let mut budget = rows.len().saturating_mul(8).max(65_536);
        while let Some(&count) = layout.lines.get(page) {
            let end = at + count as usize;
            // A tall box can leave less room below it than was available
            // on the previous sheet. Look into one more page for text.
            let limit = end + layout.lines.get(page + 1).copied().unwrap_or(0) as usize;
            // A page adjustment is a vertical insertion at its source
            // position. A probe without the box may not move it across
            // the page boundary along with the float.
            let shift = if glue.goals.between(start, limit) {
                None
            } else {
                self.candidate(rows, ps, requests, start, at..end, limit)
            };
            page += 1;
            start = at;
            at = end;
            let Some(shift) = shift else {
                continue;
            };
            let top = shift.top;
            let Some(left) = budget.checked_sub(rows.len()) else {
                break;
            };
            budget = left;
            let Err(index) = boundaries.binary_search(&top) else {
                continue;
            };
            boundaries.insert(index, top);
            let mut trial = rows.to_vec();
            for (r, &gap) in trial.iter_mut().zip(&self.original) {
                (r.before, r.pitch) = gap;
            }
            shift.place(&mut trial);
            let mut first = top;
            for span in &shift.boxes {
                trial[first].top_float = true;
                trial[first].locked |= first != top;
                first += span.len();
            }
            let next_glue = self.measure(&mut trial, ps, glue.goals.clone())?;
            let next = tex::paginate(&trial, ps, height, AMS, &boundaries, requests, &next_glue);
            if let Some(next) = next.filter(|p| p.lines.len() <= layout.lines.len()) {
                shift.place(&mut self.original);
                *layout = next;
                #[cfg(feature = "layout-trace")]
                super::super::layout_trace::accepted();
                *glue = next_glue;
                for (r, t) in rows.iter_mut().zip(trial) {
                    *r = t;
                }
                // One insertion can change every following break. Resume
                // immediately below the accepted page, using its new end.
                start = top;
                at = 0;
                page = 0;
                while at <= top {
                    at += layout.lines[page] as usize;
                    page += 1;
                }
            } else {
                boundaries.remove(index);
            }
        }
        Ok(())
    }
}
