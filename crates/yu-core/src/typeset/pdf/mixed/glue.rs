//! Explicit inline space. All distances at the document boundary are in
//! thousandths of the local em. After shaping they use the paragraph's units.
use super::{Content, Error, Glyphs, Paragraph, Run, spacing::Gap, typeset};
use std::cmp::Reverse;

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Leader {
    Dots,
    Rule,
}

impl Leader {
    pub(super) fn paint(
        self,
        canvas: &mut dyn super::Page,
        left: f32,
        right: f32,
        baseline: f32,
        em: f32,
        ink: [u8; 3],
    ) -> Result<(), Error> {
        let width = right - left;
        if width <= 0. {
            return Ok(());
        }
        match self {
            Self::Rule => canvas.rule(left, baseline - 0.399, width, 0.399, ink)?,
            Self::Dots => {
                let step = em * 0.45;
                let dot = em * 0.105;
                let count = ((width / step).floor() as usize).min(8192);
                let start = left + (width - step * (count.saturating_sub(1)) as f32 - dot) / 2.;
                for i in 0..count {
                    canvas.rule(start + i as f32 * step, baseline - dot, dot, dot, ink)?;
                }
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Flex {
    pub order: u32,
    pub weight: u32,
    /// None means the entire remaining budget is available.
    pub limit: Option<u32>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Glue {
    pub width: u32,
    pub stretch: Flex,
    pub shrink: Flex,
    /// Prefer a different wrap over breaking here, e.g. before an end mark.
    pub keep: bool,
}

impl Paragraph {
    /// The extra separator in a bibliography follows any word space.
    /// Both disappear together when the entry breaks at that position.
    pub fn bibliography_space(&mut self, size: Option<f32>) {
        self.bibliography_spaces.push(self.text.len());
        self.glue(Glue::BIBLIOGRAPHY, size);
    }

    /// The standard amsthm separator can stretch in a justified line.
    /// Keep the class-scaled natural width for labels set in a box.
    pub fn theorem_head_glue(&mut self, glue: Glue, size: Option<f32>) {
        self.article_head_space = Some(self.text.len());
        self.glue(glue, size);
    }

    pub fn leader(&mut self, g: Glue, size: Option<f32>, style: Leader) {
        self.leaders.push((self.glues.len(), style));
        self.glue(g, size);
    }

    pub fn glue(&mut self, glue: Glue, size: Option<f32>) {
        self.runs.push(Run {
            points: self.font_points,
            start: self.text.len(),
            face: 0,
            size,
            form: Default::default(),
            content: Content::Glue(self.glues.len()),
        });
        self.glues.push(glue);
        // Like a deferred box this occupies one internal object position.
        // No space character or placeholder is painted.
        self.text.push('\u{fffc}');
    }
}

impl Glue {
    /// article.cls and jsclasses use .11em plus .33em minus .07em.
    pub const BIBLIOGRAPHY: Self = Self {
        width: 110,
        stretch: Flex {
            order: 0,
            weight: 330,
            limit: Some(330),
        },
        shrink: Flex {
            order: 0,
            weight: 70,
            limit: Some(70),
        },
        keep: false,
    };

    fn scaled(self, em: f64) -> Result<Self, Error> {
        if self.stretch.weight == 0
            || self.shrink.weight == 0
            || self.shrink.limit.is_none_or(|n| n > self.width)
        {
            return Err(Error::Geometry);
        }
        let scale = |n| {
            let width = (f64::from(n) * em / 1000.).round();
            if width > u32::MAX as f64 {
                Err(Error::Overflow)
            } else {
                Ok(width as u32)
            }
        };
        let flex = |f: Flex| -> Result<Flex, Error> {
            Ok(Flex {
                limit: f.limit.map(scale).transpose()?,
                ..f
            })
        };
        Ok(Self {
            width: scale(self.width)?,
            stretch: flex(self.stretch)?,
            shrink: flex(self.shrink)?,
            ..self
        })
    }
}

mod distribute;
pub(super) mod english;
use distribute::{Claim, distribute};

pub(super) struct Slot {
    // Word spaces already have a natural advance in the shaped text.
    word: bool,
    byte: usize,
    glyph: usize,
    glue: Glue,
}

// A prefix sum gives the two widths needed during the search. Glue has
// zero advance in Piece, so even a wide but compressible piece can reach us.
#[derive(Default, Clone, Copy)]
struct Length {
    natural: u64,
    minimum: u64,
}

impl Length {
    fn add(&mut self, g: Glue) {
        self.natural += u64::from(g.width);
        self.minimum += u64::from(g.width - g.shrink.limit.unwrap());
    }
}

// A break point also stores the start of the preceding piece. When
// removing a cut keep that start for width calculations in all wrappers.
pub(super) fn join(pieces: &mut Vec<typeset::Piece>, inside: impl Fn(usize) -> bool) {
    let mut start = None;
    pieces.retain_mut(|piece| {
        if let Some((column, tracks)) = start.take() {
            piece.start_column = column;
            piece.tracks_start = tracks;
        }
        if !piece.hard && inside(piece.end) {
            start = Some((piece.start_column, piece.tracks_start));
            return false;
        }
        true
    });
}

pub(super) fn slots(
    p: &Paragraph,
    g: &Glyphs,
    em: impl Fn(usize) -> f64,
    pieces: &mut Vec<typeset::Piece>,
) -> Result<Vec<Slot>, Error> {
    let mut slots = Vec::with_capacity(p.glues.len());
    for run in &p.runs {
        if let Content::Glue(k) = run.content {
            let glyph = g.boundary(run.start).ok_or(Error::Geometry)?;
            slots.push(Slot {
                word: false,
                byte: run.start,
                glyph,
                glue: p.glues[k].scaled(em(glyph))?,
            });
        }
    }
    // U+FFFC offers breaks on both sides. Glue belongs to the following
    // box. A forced break, including the paragraph end, always wins.
    join(pieces, |end| {
        slots
            .binary_search_by_key(&end, |s| s.byte + '\u{fffc}'.len_utf8())
            .is_ok()
    });
    Ok(slots)
}

// A variable line can shrink glue down to its minimum. A break immediately
// before the glue removes it, following the fixed-width rule below.
pub(super) fn minimum(slots: &[Slot], start: usize, end: usize) -> u64 {
    let at = slots.partition_point(|s| s.byte < start || (start > 0 && s.byte == start));
    slots[at..]
        .iter()
        .take_while(|s| s.byte < end)
        .map(|s| u64::from(s.glue.width - s.glue.shrink.limit.unwrap()))
        .sum()
}

pub(super) fn layout(
    p: &Paragraph,
    index: usize,
    g: &mut Glyphs,
    em: impl Fn(usize) -> f64,
    pieces: &[typeset::Piece],
    available: impl Fn(usize) -> u32,
    slots: &[Slot],
    planned: Option<typeset::Paragraph>,
) -> Result<typeset::Paragraph, Error> {
    let mut para = match planned {
        Some(para) => para,
        None => wrap(pieces, slots, index, &available)?,
    };
    super::spacing::align(g, &p.text, &para, |_| None, &em)?;
    align(
        g,
        &p.text,
        &mut para,
        slots,
        available,
        p.block.align == super::Alignment::Justify,
        em,
    )?;
    Ok(para)
}

fn wrap(
    pieces: &[typeset::Piece],
    slots: &[Slot],
    paragraph: usize,
    available: impl Fn(usize) -> u32,
) -> Result<typeset::Paragraph, Error> {
    let n = pieces.len();
    let start = |i: usize| if i == 0 { 0 } else { pieces[i - 1].end };
    let mut prefix = Vec::with_capacity(n + 1);
    prefix.push(Length::default());
    let mut before = Vec::with_capacity(n);
    let mut total = Length::default();
    let mut spaces = slots.iter().peekable();
    for (i, piece) in pieces.iter().enumerate() {
        let leading = spaces.peek().filter(|s| i != 0 && s.byte == start(i));
        let mut skip = total;
        if let Some(s) = leading {
            skip.add(s.glue);
        }
        before.push((skip, leading.is_some_and(|s| s.glue.keep)));
        while let Some(s) = spaces.next_if(|s| s.byte < piece.end) {
            total.add(s.glue);
        }
        prefix.push(total);
    }
    // Prefer a line containing the marked suffix and some body, even if
    // fitting them together requires one more line. Otherwise use the
    // existing line count, squared slack and latest-break tie break.
    let mut best = vec![(0usize, 0usize, 0u128, Reverse(n)); n + 1];
    for i in (0..n).rev() {
        let width = u64::from(available(i));
        let (skip, detached) = before[i];
        let mut choice = None;
        for j in i + 1..=n {
            let last = &pieces[j - 1];
            let fixed = last.end_column - pieces[i].start_column;
            let min = fixed + (prefix[j].minimum - skip.minimum);
            if min > width {
                if j == i + 1 {
                    return Err(typeset::Error::TooWide {
                        paragraph,
                        source: start(i)..last.visible,
                        columns: min as usize,
                    }
                    .into());
                }
                break;
            }
            let natural = fixed + (prefix[j].natural - skip.natural);
            let cost = if j == n {
                0
            } else {
                u128::from(width.abs_diff(natural)).pow(2)
            };
            let (loose, lines, tail, _) = best[j];
            let key = (
                loose + usize::from(detached),
                lines + 1,
                cost + tail,
                Reverse(j),
            );
            if choice.is_none_or(|old| key < old) {
                choice = Some(key);
            }
            if last.hard {
                break;
            }
        }
        best[i] = choice.ok_or(Error::Geometry)?;
    }
    let mut lines = Vec::with_capacity(best[0].1);
    let mut i = 0;
    while i < n {
        let Reverse(j) = best[i].3;
        let last = &pieces[j - 1];
        lines.push(typeset::Line {
            source: start(i)..last.end,
            visible_end: last.visible,
            columns: (last.end_column - pieces[i].start_column) as u32,
        });
        i = j;
    }
    Ok(typeset::Paragraph {
        lines,
        squared_slack: best[0].2,
    })
}

// Apply the final advances once, before alignment, source hit testing
// and link rectangles. The shaping pass has already handled punctuation.
fn align(
    g: &mut Glyphs,
    text: &str,
    para: &mut typeset::Paragraph,
    slots: &[Slot],
    available: impl Fn(usize) -> u32,
    justify: bool,
    em: impl Fn(usize) -> f64,
) -> Result<(), Error> {
    let mut spaces = slots.iter().peekable();
    let mut widths = Vec::new();
    let mut claims = Vec::new();
    let mut a = 0;
    let mut pos = 0u64;
    let mut prev = 0u64;
    for (i, line) in para.lines.iter_mut().enumerate() {
        let b = g.boundary(line.visible_end).ok_or(Error::Geometry)?;
        let end = g.boundary(line.source.end).ok_or(Error::Geometry)?;
        let room = u64::from(available(i));
        let mut natural = u64::from(line.columns);
        widths.clear();
        let mut pen = prev;
        for &end in &g.ends[a..b] {
            widths.push(end - pen);
            pen = end;
        }
        claims.clear();
        // A trailing word space belongs to the source, but has no ink on
        // either line. Skip it before indexing the new line.
        while spaces.next_if(|s| s.glyph < a).is_some() {}
        let here = spaces.clone();
        while let Some(s) = spaces.next_if(|s| s.glyph < b) {
            // A leading hard break can advance the source without adding
            // a glyph. Match the byte-based rule used by both optimizers.
            if !s.word && (line.source.start == 0 || s.byte != line.source.start) {
                let width = u64::from(s.glue.width);
                widths[s.glyph - a] = width;
                natural += width;
            }
        }
        let shrink = natural > room;
        let regular = justify
            && line.source.end < text.len()
            && text[line.visible_end..line.source.end]
                .chars()
                .all(|c| c == ' ');
        for s in here.take_while(|s| s.glyph < b) {
            if s.word && !shrink && !regular {
                continue;
            }
            let at = s.glyph - a;
            if shrink && widths[at] == 0 {
                continue;
            }
            let flex = if shrink {
                s.glue.shrink
            } else {
                s.glue.stretch
            };
            if flex.limit != Some(0) {
                claims.push(Claim { at, flex });
            }
        }
        if !shrink && regular {
            for j in a + 1..b {
                if let Gap::Stretch(limit) = g.gaps[j] {
                    claims.push(Claim {
                        at: j - 1 - a,
                        flex: Flex {
                            order: 0,
                            weight: 1,
                            limit: Some(limit),
                        },
                    });
                }
            }
        }
        let residual = distribute(&mut claims, natural.abs_diff(room), &mut widths, shrink);
        if shrink && residual != 0 {
            return Err(Error::Geometry);
        }
        line.columns = (room - residual) as u32;
        for j in a..end {
            let original = g.ends[j] - prev;
            prev = g.ends[j];
            let width = widths.get(j - a).copied().unwrap_or(original);
            if width != original && g.items[j].glyph_id != super::GlyphId::new(0) {
                g.items[j].x_advance = width as f32 / em(j) as f32;
            }
            pos = pos.checked_add(width).ok_or(Error::Overflow)?;
            g.ends[j] = pos;
        }
        a = end;
    }
    Ok(())
}

#[cfg(test)]
mod tests;
