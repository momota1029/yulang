//! Conditional breaks share the shaped word. The AMS solver temporarily
//! exposes eligible OT1 ligature cuts. Other clusters stay indivisible.
mod optimum;

use super::super::book::{BreakAlgorithm, BreakPolicy, LineBalance};
use super::super::{
    Alignment, Content, Error, Flex, Glue, GlyphId, Glyphs, KrillaGlyph, Paragraph, Shaper,
    spacing, typeset,
};
use super::Slot;
use std::sync::Arc;

#[derive(Clone)]
pub(in super::super) struct Dash {
    pub(in super::super) glyph: Arc<KrillaGlyph>,
    pub(in super::super) width: u32,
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

pub(in super::super) fn discretionary_points(
    patterns: &super::super::Hyphenation,
    p: &Paragraph,
    text: &str,
    g: &Glyphs,
    owners: &[usize],
    shapers: &[Shaper<'_, '_>],
    em: impl Fn(usize) -> f64,
    budget: usize,
) -> Vec<(usize, usize, Dash)> {
    let mut points = Vec::new();
    let mut last = None;
    let japanese = p.composition.enabled && !p.composition.xe && p.slide.is_none();
    patterns.prose_points(text, japanese, |byte| {
        if points.len() > budget {
            return;
        }
        let Some(at) = g.boundary(byte) else { return };
        if at == 0 || at == g.items.len() || g.items[at].text_range.start != byte {
            return;
        }
        let k = owners[at - 1];
        let run = p.runs[k];
        let right = p.runs[owners[at]];
        if run.content != Content::Text
            || right.content != Content::Text
            || p.composition.mono.is_some_and(|m| {
                m.resize(run.face, 10.).is_some() || m.resize(right.face, 10.).is_some()
            })
        {
            return;
        }
        if last.as_ref().is_none_or(|(owner, _)| *owner != k) {
            last = Some((k, Dash::new(&shapers[run.face], em(at - 1))));
        }
        if let Some((_, Some(dash))) = &last {
            points.push((byte, at, dash.clone()));
        }
    });
    points
}

pub(in super::super) struct EnglishLines {
    balance: LineBalance,
    division_limit: u32,
    // One entry per possible line end, including the forced ones.
    ends: Vec<End>,
    justify: bool,
    centered: bool,
    em: u64,
}

struct End {
    dash: Option<Dash>,
    compound: bool,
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

// A list marker, a Japanese run or a shaped area can select the ordinary
// wrapper after an AMS formula has been split. Keep its components on one
// line, restoring the operator spaces in both the search and the drawing.
pub(in super::super) fn fixed_formula_spaces(
    p: &Paragraph,
    g: &mut Glyphs,
    pieces: &mut Vec<Piece>,
    em: impl Fn(usize) -> f64,
) -> Result<(), Error> {
    super::join(pieces, |end| {
        p.inline_cuts.binary_search_by_key(&end, |s| s.byte).is_ok()
    });
    let mut shift = 0u64;
    let mut cuts = p.inline_cuts.iter().peekable();
    let mut glyphs = g.items.iter().zip(&mut g.ends).enumerate().peekable();
    for piece in pieces {
        piece.start_column = piece
            .start_column
            .checked_add(shift)
            .ok_or(Error::Overflow)?;
        while let Some((i, (item, end))) =
            glyphs.next_if(|(_, (item, _))| item.text_range.end <= piece.end)
        {
            if let Some(cut) = cuts.next_if(|c| c.byte == item.text_range.end) {
                let width = (f64::from(cut.gap.space()) * em(i) / 1000.).round() as u64;
                shift = shift.checked_add(width).ok_or(Error::Overflow)?;
            }
            *end = end.checked_add(shift).ok_or(Error::Overflow)?;
        }
        piece.end_column = piece.end_column.checked_add(shift).ok_or(Error::Overflow)?;
    }
    if cuts.next().is_some() {
        return Err(Error::Geometry);
    }
    Ok(())
}

impl EnglishLines {
    pub(in super::super) fn new(
        p: &Paragraph,
        g: &Glyphs,
        owners: &[usize],
        shapers: &[Shaper<'_, '_>],
        em: impl Fn(usize) -> f64,
        base: f64,
        policy: BreakPolicy,
        division_limit: u32,
        pieces: &mut Vec<Piece>,
        slots: &mut Vec<Slot>,
        budget: &mut usize,
    ) -> Result<Self, Error> {
        let justify = p.block.align == Alignment::Justify;
        if justify {
            word_spaces(g, &p.text, slots);
        }
        let points = p
            .english
            .as_ref()
            .filter(|_| division_limit > 0 && policy.line_settings.hyphen < 10_000)
            .and_then(|s| s.hyphenation.as_ref())
            .map_or_else(Vec::new, |patterns| {
                let selected = patterns.for_layout(
                    policy.lines == BreakAlgorithm::Tex,
                    p.article_ink,
                    policy.line_settings.hyphen_patterns,
                );
                discretionary_points(&selected, p, &p.text, g, owners, shapers, &em, *budget)
            });
        *budget = budget
            .checked_sub(points.len())
            .ok_or(typeset::Error::PieceLimit)?;
        let mut ends = typeset::reserve(pieces.len() + points.len())?;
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
                compound: !part.hard
                    && part.visible == part.end
                    && super::super::runs::continues_word(&p.text, part.end),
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
            let mut out = typeset::reserve(pieces.len() + candidates.len())?;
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
            division_limit,
            balance: if policy.lines == BreakAlgorithm::Yumark {
                policy.line_settings.balance
            } else {
                LineBalance::YUMARK
            },
            ends,
            justify,
            centered: p.article_ink && p.block.align == Alignment::Center,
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
mod tests;
