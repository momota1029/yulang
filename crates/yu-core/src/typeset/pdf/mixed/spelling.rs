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
            out.references.push((rebased, target.clone()));
        }
        self.text = out.text;
        self.runs = out.runs;
        self.glues = out.glues;
        self.bibliography_spaces = out.bibliography_spaces;
        self.inline_cuts = out.inline_cuts;
        self.line_gaps = out.line_gaps;
        self.script_signs = out.script_signs;
        self.slots = out.slots;
        self.colors = out.colors;
        self.references = out.references;
        self.set_equation_tag(None);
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
                    out.append_text(&self.text[from..to], run.face, run.size, run.form);
                    continue;
                }
                Content::Page(n) => {
                    let mut slot = self.slots[n].clone();
                    slot.run = out.runs.len();
                    out.slots.push(slot);
                    Content::Page(out.slots.len() - 1)
                }
                Content::Glue(n) => {
                    if self.bibliography_spaces.binary_search(&run.start).is_ok() {
                        out.bibliography_spaces.push(out.text.len());
                    }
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
        // Vertical space belongs to the newline on its left. A source
        // substitution immediately after the newline must not erase it.
        for &(byte, gap) in &self.line_gaps {
            if bytes.start < byte && byte <= bytes.end {
                out.line_gaps.push((base + (byte - bytes.start), gap));
            }
        }
        for &byte in &self.script_signs {
            if bytes.contains(&byte) {
                out.script_signs.push(base + (byte - bytes.start));
            }
        }
        // A gap belongs to a pair of adjacent math boxes. Keep it only
        // when both boxes survived in this fragment.
        for &space in &self.inline_cuts {
            if bytes.start < space.byte && space.byte < bytes.end {
                let mut kept = space;
                kept.byte = base + (space.byte - bytes.start);
                out.inline_cuts.push(kept);
            }
        }
        for &(byte, color) in &self.colors {
            if bytes.contains(&byte) && (bytes.start == 0 || byte != bytes.start) {
                out.colors.push((base + (byte - bytes.start), color));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Alignment, Flex, Glue, Heading, MathBreak, Object, PageSlot, Slide};
    use super::Paragraph;

    fn object(width: u32) -> Object {
        Object {
            id: 7,
            width,
            up: 700,
            down: 150,
        }
    }

    #[test]
    fn source_reveal_keeps_vertical_space_only_on_surviving_breaks() {
        let mut p = Paragraph::default();
        p.text("ab\n");
        p.space_after_break(500).unwrap();
        p.text("cd\n");
        p.space_after_break(-1000).unwrap();
        p.text("ef");
        assert!(p.show_spelling(0..2, "題"));
        assert_eq!(p.line_gaps, [(4, 500), (7, -1000)]);
        assert!(p.show_spelling(4..7, "next"));
        assert_eq!(p.line_gaps, [(4, 500)]);
        assert!(p.show_spelling(0..p.byte_len(), "raw\nsource"));
        assert!(p.line_gaps.is_empty());
    }

    #[test]
    fn revealing_a_prefix_rebases_the_next_equations_operator_spaces() {
        let mut p = Paragraph::default();
        p.text("A");
        p.spaced_inline(
            object(700),
            object(200),
            vec![
                (MathBreak::Relation(50), object(200)),
                (MathBreak::Relation(50), object(200)),
            ],
            None,
            &[0],
        );
        assert!(p.show_spelling(0..1, "関係式"));
        let start = "関係式".len();
        let step = '\u{fffc}'.len_utf8();
        assert_eq!(p.inline_cuts.len(), 2);
        assert_eq!(p.inline_cuts[0].byte, start + step);
        assert!(p.inline_cuts[0].joined);
        assert_eq!(p.inline_cuts[1].byte, start + 2 * step);
        assert!(!p.inline_cuts[1].joined);
        assert!(p.show_spelling(start..p.plain_text().len(), "$x = y$"));
        assert!(p.inline_cuts.is_empty());
    }

    #[test]
    fn displays_become_plain_text_without_changing_page_policy() {
        let size = Some(11.);
        let split = Paragraph::breakable_display(
            object(500),
            object(200),
            vec![(MathBreak::Relation(50), object(250))],
            25,
            size,
        )
        .unwrap();
        let rows = Paragraph::multline(vec![object(200), object(500)], 25, size).unwrap();
        for mut p in [split, rows, Paragraph::styled_display(object(100), size)] {
            p.end_label = Some("(1)".to_owned());
            p.keep_next = true;
            p.keep_whole = true;
            p.full_width = true;
            p.slide = Some(Box::new(Slide {
                page: 1,
                step: 2,
                panel: None,
                title: false,
            }));
            p.set_initial_ink([1, 2, 3]);
            let align = p.block.align;
            assert!(p.show_spelling(0..p.byte_len(), "$$:first\nx=y\n$$"));
            assert_eq!(p.plain_text(), "$$:first\nx=y\n$$");
            assert!(p.keep_next && p.keep_whole && p.full_width && p.block.align == align);
            assert_eq!(p.slide.unwrap().step, 2);
            assert!(p.end_label.is_none() && p.multline.is_empty() && p.equation.is_none());
            assert_eq!(p.runs[0].size, size);
            assert_eq!(p.colors, [(0, [1, 2, 3])]);
        }
        let mut grid = Paragraph::grid(vec![vec!["label".into()]], 1, size);
        grid.block.align = Alignment::Center;
        assert!(grid.show_spelling(0..grid.byte_len(), ""));
        assert!(grid.cells.is_empty() && grid.block.align == Alignment::Center);
        assert_eq!(grid.plain_text(), " ");
    }

    #[test]
    fn revealing_source_does_not_merge_emphasis_with_adjacent_italics() {
        use super::super::runs::TextForm;

        let mut p = Paragraph::default();
        p.styled_text("甲", 2, None);
        p.emphasis_from(0);
        p.styled_text("乙", 2, None);
        let start = p.byte_len();
        p.text("x");
        let end = p.byte_len();
        p.styled_text("丙", 2, None);
        p.emphasis_from(end);
        p.styled_text("丁", 2, None);
        assert!(p.show_spelling(start..end, "$x$"));
        assert_eq!(p.plain_text(), "甲乙$x$丙丁");
        assert_eq!(p.runs.len(), 5);
        for (i, run) in p.runs.iter().enumerate() {
            assert_eq!(run.form == TextForm::Emphasis, i == 0 || i == 3);
        }
    }

    #[test]
    fn citations_keep_surrounding_styles_links_and_inline_objects() {
        let build = |raw| {
            let mut p = Paragraph::default();
            p.reference("参照", 1, None, 5);
            p.set_ink([9, 8, 7]);
            p.styled_text("から", 1, None);
            if raw {
                p.styled_text(r"\bib:key", 1, None);
            } else {
                p.reference("[3]", 1, None, 7);
            }
            p.set_ink([4, 5, 6]);
            p.object(object(100));
            p.reference("後", 2, Some(14.), 8);
            p
        };
        let mut p = build(false);
        let start = p.plain_text().find('[').unwrap();
        assert!(p.show_spelling(start..start + 3, r"\bib:key"));
        assert!(p == build(true));
    }

    #[test]
    fn reservations_and_glue_still_address_their_own_runs_after_a_replacement() {
        let flex = Flex {
            limit: Some(0),
            weight: 1,
            order: 0,
        };
        let glue = Glue {
            width: 200,
            stretch: flex,
            shrink: flex,
            keep: false,
        };
        let build = |raw| {
            let mut p = Paragraph::default();
            p.text("A");
            if raw {
                p.text("raw");
            } else {
                p.glue(glue, None);
                p.deferred_text(0, "8", "first".into(), 0, None);
            }
            p.glue(glue, None);
            p.deferred_text(1, "8", "second".into(), 1, Some(9.));
            p.page_reference(
                PageSlot {
                    description: "page".into(),
                    sample: "88".into(),
                    target: 3,
                    trailing: false,
                },
                1,
                None,
            );
            p
        };
        let mut p = build(false);
        assert!(p.show_spelling(1..7, "raw"));
        assert!(p == build(true));
    }

    #[test]
    fn partial_links_and_invalid_utf8_boundaries_leave_the_original_intact() {
        let mut p = Paragraph::default();
        p.heading = Some(Heading::Section("Title".into()));
        p.reference("題名", 1, Some(12.), 3);
        let original = p.clone();
        for bytes in [0..3, 1..6, 0..7] {
            assert!(!p.show_spelling(bytes, "bad"));
            assert!(p == original);
        }
        assert!(p.show_spelling(0..6, "#:section 題名"));
        assert!(p.heading == original.heading && p.references.is_empty());
    }
}
