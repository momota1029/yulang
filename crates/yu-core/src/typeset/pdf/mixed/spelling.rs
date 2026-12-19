//! Replace resolved display content on a preview copy. Paragraph identity
//! and pagination metadata stay in place, so labels keep their targets.
use super::{Content, Paragraph, Run};
use std::ops::Range;

impl Paragraph {
    /// Replace a UTF-8 byte range in `plain_text()` with inert source text.
    /// Returns false without changing the paragraph for an invalid range,
    /// partial display or split link. External origins and footnote anchors
    /// belong to the caller, which must rebase them along with this change.
    pub fn show_spelling(&mut self, bytes: Range<usize>, raw: &str) -> bool {
        let whole = bytes.start == 0 && bytes.end == self.text.len();
        if self.text.get(bytes.clone()).is_none()
            || (!whole
                && (bytes.is_empty()
                    || !self.cells.is_empty()
                    || !self.multline.is_empty()
                    || self.equation.is_some()
                    || self.end_label.is_some()))
        {
            return false;
        }

        let mut out = Self::default();
        self.copy_fragment(0..bytes.start, &mut out);
        let style = self.runs.iter().rev().find(|r| r.start <= bytes.start);
        let ink = |at| {
            self.colors
                .iter()
                .rev()
                .find(|(i, _)| *i <= at)
                .map_or([0; 3], |(_, color)| *color)
        };
        out.set_ink(ink(bytes.start));
        let raw = if whole && raw.is_empty() { " " } else { raw };
        out.styled_text(raw, style.map_or(0, |r| r.face), style.and_then(|r| r.size));
        let next = out.text.len();
        if bytes.end < self.text.len() {
            out.set_ink(ink(bytes.end));
            self.copy_fragment(bytes.end..self.text.len(), &mut out);
        }
        for (link, target) in &self.references {
            let rebased = if link.end <= bytes.start {
                link.clone()
            } else if link.start >= bytes.end {
                next + (link.start - bytes.end)..next + (link.end - bytes.end)
            } else if bytes.start <= link.start && link.end <= bytes.end {
                continue;
            } else {
                return false;
            };
            out.references.push((rebased, *target));
        }
        self.text = out.text;
        self.runs = out.runs;
        self.glues = out.glues;
        self.slots = out.slots;
        self.colors = out.colors;
        self.references = out.references;
        self.end_label = None;
        self.cells.clear();
        self.multline.clear();
        self.equation = None;
        true
    }

    fn copy_fragment(&self, bytes: Range<usize>, out: &mut Self) {
        if bytes.is_empty() {
            return;
        }
        let base = out.text.len();
        for (i, &run) in self.runs.iter().enumerate() {
            let from = run.start.max(bytes.start);
            let to = self
                .runs
                .get(i + 1)
                .map_or(bytes.end, |r| r.start.min(bytes.end));
            if from >= to {
                continue;
            }
            // Object markers are a single scalar, so a valid cut cannot
            // split them. Compact slot indices and their reverse run links.
            let content = match run.content {
                Content::Text => {
                    out.styled_text(&self.text[from..to], run.face, run.size);
                    continue;
                }
                Content::Page(n) => {
                    let mut slot = self.slots[n].clone();
                    slot.run = out.runs.len();
                    out.slots.push(slot);
                    Content::Page(out.slots.len() - 1)
                }
                Content::Glue(n) => {
                    out.glues.push(self.glues[n]);
                    Content::Glue(out.glues.len() - 1)
                }
                c => c,
            };
            out.runs.push(Run {
                start: out.text.len(),
                content,
                ..run
            });
            out.text.push_str(&self.text[from..to]);
        }
        for &(byte, color) in &self.colors {
            if bytes.contains(&byte) && (bytes.start == 0 || byte != bytes.start) {
                out.colors.push((base + (byte - bytes.start), color));
            }
        }
    }
}
