//! Conditional breaks share the already shaped word. A candidate at a
//! ligature interior has no glyph boundary and is not offered to the solver.
mod optimum;

use super::super::{
    Alignment, Content, Error, Flex, Glue, GlyphId, Glyphs, KrillaGlyph, Paragraph, Shaper,
    spacing, typeset,
};
use super::Slot;
use std::sync::Arc;

#[derive(Clone)]
struct Dash {
    glyph: Arc<KrillaGlyph>,
    width: u32,
}

impl Dash {
    fn new(shaper: &Shaper<'_, '_>, em: f64) -> Option<Self> {
        let face = &shaper.face;
        let id = face.glyph_index('-')?;
        let advance = f64::from(face.glyph_hor_advance(id)?) / f64::from(face.units_per_em());
        let width = (advance * em).round() as u32;
        let glyph = KrillaGlyph::new(
            GlyphId::new(id.0.into()),
            advance as f32,
            0.,
            0.,
            0.,
            0..0,
            None,
        );
        (width > 0).then(|| Self {
            glyph: Arc::new(glyph),
            width,
        })
    }
}

pub(in super::super) struct EnglishLines {
    // One entry per possible line end, including the forced ones.
    ends: Vec<End>,
    justify: bool,
    em: u64,
}

struct End {
    dash: Option<Dash>,
    after: Size,
    before: Size,
    keep: bool,
}

#[derive(Default, Clone, Copy)]
struct Size {
    added: u64,
    stretch: u64,
    shrink: u64,
}

impl Size {
    fn add(&mut self, s: &Slot) {
        if !s.word {
            self.added += u64::from(s.glue.width);
        }
        self.stretch += u64::from(s.glue.stretch.limit.unwrap_or(u32::MAX));
        self.shrink += u64::from(s.glue.shrink.limit.unwrap());
    }
}

type Piece = typeset::Piece;

impl EnglishLines {
    pub(in super::super) fn new(
        p: &Paragraph,
        g: &Glyphs,
        owners: &[usize],
        shapers: &[Shaper<'_, '_>],
        em: impl Fn(usize) -> f64,
        base: f64,
        pieces: &mut Vec<Piece>,
        slots: &mut Vec<Slot>,
        budget: &mut usize,
    ) -> Result<Self, Error> {
        let justify = p.block.align == Alignment::Justify;
        if justify {
            word_spaces(g, &p.text, slots);
        }
        let mut points = Vec::new();
        if let Some(patterns) = p.english.as_ref().and_then(|s| s.hyphenation.as_ref()) {
            let mut last = None;
            patterns.points(&p.text, |byte| {
                if points.len() > *budget {
                    return;
                }
                let Some(at) = g.boundary(byte) else { return };
                if at == 0 || at == g.items.len() || g.items[at].text_range.start != byte {
                    return;
                }
                let k = owners[at - 1];
                let run = p.runs[k];
                if run.content != Content::Text || p.runs[owners[at]].content != Content::Text {
                    return;
                }
                if last.as_ref().is_none_or(|(owner, _)| *owner != k) {
                    last = Some((k, Dash::new(&shapers[run.face], em(at - 1))));
                }
                if let Some((_, Some(dash))) = &last {
                    points.push((byte, at, dash.clone()));
                }
            });
        }
        *budget = budget
            .checked_sub(points.len())
            .ok_or(typeset::Error::PieceLimit)?;
        let mut ends = Vec::with_capacity(pieces.len() + points.len());
        let mut spaces = slots.iter().peekable();
        let mut sum = Size::default();
        let mut start = 0;
        let mut record = |part: &Piece, dash| {
            while let Some(slot) = spaces.next_if(|s| s.byte < start) {
                sum.add(slot);
            }
            let mut before = sum;
            let mut keep = false;
            // Leading glue loses its natural width and cannot shrink, but
            // it can still stretch (for example before a right-aligned mark).
            if let Some(s) = spaces
                .peek()
                .filter(|s| !s.word && start > 0 && s.byte == start)
            {
                before.add(s);
                before.stretch = sum.stretch;
                keep = s.glue.keep;
            }
            while let Some(s) = spaces.next_if(|s| s.byte < part.visible) {
                sum.add(s);
            }
            ends.push(End {
                dash,
                before,
                after: sum,
                keep,
            });
            start = part.end;
        };
        if points.is_empty() {
            for part in pieces {
                record(part, None);
            }
        } else {
            let mut candidates = points.into_iter().peekable();
            let mut out = Vec::with_capacity(pieces.len() + candidates.len());
            for mut part in pieces.drain(..) {
                let mut cursor = None;
                let mut width = part.start_column;
                while let Some((byte, at, dash)) = candidates.next_if(|c| c.0 < part.visible) {
                    let from = match cursor {
                        Some(i) => i,
                        None => g
                            .boundary(out.last().map_or(0, |p: &Piece| p.end))
                            .ok_or(Error::Geometry)?,
                    };
                    if at <= from {
                        continue;
                    }
                    // Include fixed Japanese spacing *inside* this fragment.
                    // A split inside an ASCII word has no boundary correction.
                    width += g.position(at) - g.position(from);
                    for gap in &g.gaps[from + 1..at] {
                        match gap {
                            spacing::Gap::Tight(n) => width -= u64::from(*n),
                            spacing::Gap::Quarter(n) => width += u64::from(*n),
                            _ => {}
                        }
                    }
                    if cursor.is_none() && spacing::is_opening(g, &p.text, from) {
                        width -= (em(from).round() as u64) / 2;
                    }
                    let cut = Piece {
                        end: byte,
                        visible: byte,
                        start_column: part.start_column,
                        end_column: width,
                        hard: false,
                        last: false,
                        heading: false,
                        tracks_start: part.tracks_start,
                        tracks_end: part.tracks_start,
                    };
                    record(&cut, Some(dash));
                    out.push(cut);
                    part.start_column = width;
                    cursor = Some(at);
                }
                record(&part, None);
                out.push(part);
            }
            *pieces = out;
        }
        Ok(Self {
            ends,
            justify,
            em: (base as u64).max(1),
        })
    }

    // The part that disappears when a candidate is extended is not a
    // lower bound on later candidates, even in a variable-width frame.
    pub(in super::super) fn minimum(&self, pieces: &[Piece], i: usize, j: usize) -> (u64, u64) {
        let (natural, shrink, _) = self.size(pieces, i, j);
        (natural - shrink, self.dash_width(j))
    }

    fn dash_width(&self, j: usize) -> u64 {
        self.ends[j - 1]
            .dash
            .as_ref()
            .map_or(0, |d| u64::from(d.width))
    }

    fn size(&self, pieces: &[Piece], i: usize, j: usize) -> (u64, u64, u64) {
        let a = self.ends[i].before;
        let last = &self.ends[j - 1];
        let b = last.after;
        let advance = pieces[j - 1].end_column - pieces[i].start_column;
        let dash = self.dash_width(j);
        (
            advance + (b.added - a.added) + dash,
            b.shrink - a.shrink,
            b.stretch - a.stretch,
        )
    }

    pub(in super::super) fn layout(
        &self,
        p: &Paragraph,
        index: usize,
        g: &mut Glyphs,
        em: impl Fn(usize) -> f64,
        pieces: &[Piece],
        available: impl Fn(usize) -> u32,
        slots: &[Slot],
        planned: Option<typeset::Paragraph>,
        marks: &mut Vec<(usize, Arc<KrillaGlyph>)>,
    ) -> Result<typeset::Paragraph, Error> {
        let mut para = match planned {
            Some(para) => para,
            None => self.wrap(pieces, index, &available)?,
        };
        spacing::align(g, &p.text, &para, |_| None, &em)?;
        let mut i = 0;
        for line in &mut para.lines {
            while pieces[i].end < line.source.end {
                i += 1;
            }
            if let Some(dash) = &self.ends[i].dash {
                line.columns = line
                    .columns
                    .checked_add(dash.width)
                    .ok_or(Error::Overflow)?;
                let end = g.boundary(line.visible_end).ok_or(Error::Geometry)?;
                marks.push((end, dash.glyph.clone()));
            }
            i += 1;
        }
        super::align(g, &p.text, &mut para, slots, available, self.justify, em)?;
        Ok(para)
    }
}

// Only interior ASCII spaces are elastic. The glyph and its source bytes
// remain present when its advance changes. A trailing space is discarded
// by the ordinary visible-end rule before distributing glue.
fn word_spaces(g: &Glyphs, text: &str, slots: &mut Vec<Slot>) {
    let explicit = slots.len();
    for (glyph, item) in g.items.iter().enumerate() {
        let range = item.text_range.clone();
        if &text[range.clone()] != " " || range.start == 0 || range.end == text.len() {
            continue;
        }
        let width = (g.position(glyph + 1) - g.position(glyph)) as u32;
        if width == 0 {
            continue;
        }
        let flex = |limit| Flex {
            order: 0,
            weight: 1,
            limit: Some(limit),
        };
        slots.push(Slot {
            byte: range.start,
            glyph,
            word: true,
            glue: Glue {
                width,
                stretch: flex(width),
                shrink: flex(width / 3),
                keep: false,
            },
        });
    }
    if explicit > 0 {
        slots.sort_unstable_by_key(|s| s.byte);
    }
}

#[cfg(test)]
mod boundaries {
    use super::*;
    use std::ops::Range;

    fn part(end: usize, columns: Range<u64>, hard: bool) -> Piece {
        Piece {
            end,
            visible: end,
            start_column: columns.start,
            end_column: columns.end,
            hard,
            last: false,
            heading: false,
            tracks_start: 0,
            tracks_end: 0,
        }
    }

    fn glyph(id: u32, range: Range<usize>) -> KrillaGlyph {
        KrillaGlyph::new(GlyphId::new(id), 0., 0., 0., 0., range, None)
    }

    #[test]
    fn discretionary_width_error_names_the_fragment_that_cannot_fit() {
        let mut pieces = [
            part(2, 0..2, false),
            part(4, 2..11, false),
            part(5, 11..12, false),
            part(6, 12..27, true),
        ];
        let ends = (0..4)
            .map(|i| End {
                dash: (i == 1).then(|| Dash {
                    glyph: Arc::new(glyph(1, 0..0)),
                    width: 3,
                }),
                before: Size::default(),
                after: Size::default(),
                keep: false,
            })
            .collect();
        let plan = EnglishLines {
            ends,
            justify: true,
            em: 10,
        };
        let failure = |pieces: &[Piece]| {
            let Err(Error::Layout(typeset::Error::TooWide {
                paragraph: 7,
                source,
                columns,
            })) = plan.wrap(pieces, 7, |_| 10)
            else {
                panic!("missing overwide source")
            };
            (source, columns)
        };
        // The 9-unit fragment plus a hyphen is too wide but continuing
        // with the 1-unit suffix succeeds. Only the last word is too wide.
        assert_eq!(failure(&pieces), (5..6, 15));
        // Now the same word fits neither with the mark nor as a whole.
        pieces[2].end_column = 14;
        pieces[3].start_column = 14;
        assert_eq!(failure(&pieces), (2..4, 12));
    }

    #[test]
    fn discretionary_lines_keep_leading_stretch_after_a_glyphless_break() {
        let mut p = Paragraph::default();
        p.text("\n");
        let flex = |limit| Flex {
            order: 0,
            weight: 1,
            limit: Some(limit),
        };
        p.glue(
            Glue {
                width: 100,
                stretch: flex(9),
                shrink: flex(3),
                keep: false,
            },
            None,
        );
        p.text("x");
        let mut g = Glyphs {
            items: vec![glyph(0, 1..4), glyph(1, 4..5)],
            ends: vec![0, 10],
            gaps: vec![spacing::Gap::Fixed; 2],
            ..Glyphs::default()
        };
        let mut pieces = vec![
            Piece {
                visible: 0,
                ..part(1, 0..0, true)
            },
            part(5, 0..10, true),
        ];
        let em = |_| 1000.;
        let mut slots = super::super::slots(&p, &g, em, &mut pieces).unwrap();
        let plan = EnglishLines::new(
            &p,
            &g,
            &[],
            &[],
            em,
            1000.,
            &mut pieces,
            &mut slots,
            &mut 10,
        )
        .unwrap();
        assert_eq!(plan.size(&pieces, 1, 2), (10, 0, 9));
        let layout = plan
            .layout(
                &p,
                0,
                &mut g,
                em,
                &pieces,
                |_| 15,
                &slots,
                None,
                &mut vec![],
            )
            .unwrap();
        assert_eq!(layout.lines[1].columns, 15);
        assert_eq!(g.ends, [5, 15]);
    }
}
