//! A breakable frame has one source title, one set of labels and a
//! sequence of disjoint body lines. Overlays instead accumulate their ink.
use super::{Error, Flow, Paragraph, Row, error, tex::Heading};

#[derive(Clone, PartialEq)]
pub(in super::super) struct Breaks {
    pub(super) fraction: f32,
    pub(super) forced: bool,
    // One entry per shaped row, preserving its original byte offsets.
    pub(super) lines: Vec<(usize, u64)>,
}

impl Paragraph {
    /// Enable measured Beamer continuation pages for an in-flow block.
    /// An absolute panel (including the title) stays on every page.
    pub fn frame_breaks(&mut self, fraction: f32, forced: bool) -> bool {
        if !(0.0001..=1.).contains(&fraction) || !self.slide_format.is_some_and(|s| s.themed()) {
            return false;
        }
        self.slide_breaks = Some(Box::new(Breaks {
            fraction,
            forced,
            lines: vec![],
        }));
        true
    }

    pub(in super::super) fn first_step(&self) -> usize {
        self.slide_breaks
            .as_ref()
            .and_then(|p| p.lines.first())
            .map_or_else(
                || self.slide.as_ref().map_or(0, |s| s.step),
                |&(step, _)| step,
            )
    }
}

// Store each row once. Even a long title or a fixed panel spanning
// hundreds of continuations should only be copied for the page being
// painted. A target that asks for one page never materializes the others.
pub(in super::super) struct Sheets {
    fixed: Vec<(usize, Option<Heading>)>,
    body: Vec<Vec<usize>>,
}

impl Sheets {
    pub(in super::super) fn page(&self, rows: &[Row], page: usize) -> Vec<Row> {
        let mut body = self.body[page].iter().copied().peekable();
        let mut out = Vec::with_capacity(body.len() + self.fixed.len());
        for &(i, heading) in &self.fixed {
            while let Some(at) = body.next_if(|&b| b < i) {
                out.push(rows[at].clone());
            }
            match heading {
                Some(Heading::First) if page != 0 => (),
                Some(Heading::Next) if page == 0 => (),
                _ => out.push(rows[i].clone()),
            }
        }
        out.extend(body.map(|at| rows[at].clone()));
        out
    }
}

impl Flow {
    pub(in super::super) fn has_continuations(&self) -> bool {
        self.frames.iter().any(|f| f.continuations > 1)
    }

    /// Split body rows only. Several rows can refer to the same paragraph
    /// and even a single run can cover more than one physical page.
    pub(in super::super) fn sheets(
        &self,
        index: usize,
        rows: &[Row],
        ps: &[Paragraph],
    ) -> Result<Option<Sheets>, Error> {
        let n = self.frames[index].continuations;
        if n == 0 {
            return Ok(None);
        }
        let mut sheets = Sheets {
            fixed: Vec::new(),
            body: vec![Vec::new(); n],
        };
        let mut offset = 0;
        for group in rows.chunk_by(|a, b| a.paragraph == b.paragraph) {
            if let Some(breaks) = &ps[group[0].paragraph].slide_breaks {
                if breaks.lines.len() != group.len() {
                    return Err(error(index, "frame lines changed after measuring"));
                }
                for (i, &(page, _)) in breaks.lines.iter().enumerate() {
                    sheets
                        .body
                        .get_mut(page)
                        .ok_or_else(|| error(index, "invalid frame page"))?
                        .push(offset + i);
                }
            } else {
                let heading = ps[group[0].paragraph].slide_format.and_then(|s| s.heading);
                sheets
                    .fixed
                    .extend((offset..offset + group.len()).map(|i| (i, heading)));
            }
            offset += group.len();
        }
        Ok(Some(sheets))
    }
}
