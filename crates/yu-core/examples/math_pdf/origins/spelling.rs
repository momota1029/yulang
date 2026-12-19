//! Edit one source scope in the already evaluated, numbered paragraphs.
//! The reference index and all other paragraphs keep their original IDs.
use super::*;
use yu_core::typeset::pdf::mixed::Paragraph;

pub(crate) struct Spelling<'a> {
    pub file: Option<&'a Path>,
    pub span: Range<usize>,
    pub text: &'a str,
    pub display: bool,
}

impl Origins {
    pub(crate) fn show_spelling(
        &mut self,
        paragraphs: &mut [Paragraph],
        edit: Spelling<'_>,
    ) -> Option<()> {
        let matches = |site: &Site| {
            !site.literal && site.file.as_deref() == edit.file && site.span == edit.span
        };
        let mut output = Vec::with_capacity(self.runs.len());
        let mut shown = false;
        for runs in self.runs.chunk_by(|a, b| a.paragraph == b.paragraph) {
            let paragraph = runs[0].paragraph;
            let selected = |r: &Run| r.sites.iter().any(&matches);
            let range = runs
                .iter()
                .position(selected)
                .map(|first| first..runs.iter().rposition(selected).unwrap() + 1);
            let mut new_end = 0;
            if let Some(selected_range) = &range {
                let group = &runs[selected_range.clone()];
                if !group.iter().all(selected) {
                    return None;
                }
                let bytes = group[0].bytes.start..group.last()?.bytes.end;
                let raw = if shown { "" } else { edit.text };
                if !paragraphs
                    .get_mut(paragraph)?
                    .show_spelling(bytes.clone(), raw)
                {
                    return None;
                }
                new_end = bytes.start + raw.len();
                // Keep display math centered even while editing the delimiters.
                if edit.display {
                    paragraphs[paragraph].block.indent = 0;
                    paragraphs[paragraph].block.align =
                        yu_core::typeset::pdf::mixed::Alignment::Center;
                }
                for p in paragraphs.iter_mut() {
                    if let Some((owner, at)) = &mut p.bottom_at
                        && *owner == paragraph
                    {
                        if *at >= bytes.end {
                            *at = new_end + (*at - bytes.end);
                        } else if *at >= bytes.start {
                            *at = bytes.start;
                        }
                    }
                }
                shown = true;
            }
            for (i, r) in runs.iter().enumerate() {
                if let Some(active) = &range
                    && active.contains(&i)
                {
                    if active.start == i && new_end > r.bytes.start {
                        let mut site = r.sites.iter().find(|s| matches(s))?.clone();
                        site.literal = true;
                        site.span.end = edit.span.start + edit.text.len();
                        output.push(Run {
                            paragraph,
                            bytes: r.bytes.start..new_end,
                            sites: vec![site],
                            omitted: Vec::new(),
                            gaps: Vec::new(),
                            spelling: true,
                        });
                    }
                    continue;
                }
                let mut run = r.clone();
                if let Some(active) = &range
                    && i >= active.end
                {
                    let end = runs[active.end - 1].bytes.end;
                    run.bytes = new_end + (r.bytes.start - end)..new_end + (r.bytes.end - end);
                }
                for site in &mut run.sites {
                    if site.file.as_deref() != edit.file {
                        continue;
                    }
                    let shift = |at: usize| {
                        if at >= edit.span.end {
                            edit.span.start + edit.text.len() + (at - edit.span.end)
                        } else {
                            at
                        }
                    };
                    site.span = shift(site.span.start)..shift(site.span.end);
                }
                output.push(run);
            }
        }
        self.runs = output;
        shown.then_some(())
    }
}
