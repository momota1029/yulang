//! Reuse only the result of runs::prepare, before pagination adjusts any
//! baselines, swaps columns or attaches notes. Every row is paragraph-local.
//! Match at both ends so one insertion does not discard the entire suffix.
use super::{
    Data, Error, Geometry, NonZeroU32, Paragraph, Row, Shaper, book::TextFrame, prepare,
    runs::Shaped,
};

/// Keeps at most one generation of prepared lines. Dropping this value
/// releases both the paragraph data and the body fonts. No PDF is cached.
#[derive(Default)]
pub struct LineCache {
    fonts: Vec<Data>,
    entries: Vec<Option<(Local, Shaped)>>,
    reused: usize,
}

impl LineCache {
    pub fn reused_paragraphs(&self) -> usize {
        self.reused
    }

    pub(super) fn begin(&mut self, fonts: &[Data], count: usize) -> Pass<'_> {
        let same = self.fonts.len() == fonts.len()
            && self
                .fonts
                .iter()
                .zip(fonts)
                .all(|(a, b)| std::ptr::eq(a.as_ref(), b.as_ref()) || a.as_ref() == b.as_ref());
        if !same {
            self.entries.clear();
        }
        self.reused = 0;
        Pass {
            old: self,
            next: Vec::with_capacity(count),
            count,
        }
    }
}

struct Local {
    input: Paragraph,
    measure: Measure,
    rows: Vec<Row>,
    pieces: usize,
    length: NonZeroU32,
}

#[derive(PartialEq)]
struct Measure {
    columns: u32,
    list_inset: u32,
    size: f32,
    scale: f32,
    ascent: f32,
    descent: f32,
    frame: Option<TextFrame>,
}

pub(super) struct Pass<'a> {
    old: &'a mut LineCache,
    next: Vec<Local>,
    count: usize,
}

impl Pass<'_> {
    pub(super) fn lines<'a>(
        &mut self,
        p: &'a Paragraph,
        index: usize,
        shapers: &mut [Shaper<'_, 'a>],
        geo: &Geometry<'_>,
        marker: Option<&super::list::Marker<'_>>,
        budget: &mut usize,
        rows: &mut Vec<Row>,
    ) -> Result<(Shaped, NonZeroU32), Error> {
        let measure = Measure {
            columns: geo.width.get(),
            list_inset: marker.map_or(0, |m| m.inset),
            size: geo.settings.size,
            scale: geo.scale,
            ascent: geo.ascent,
            descent: geo.descent,
            frame: geo.frame,
        };
        let old = &mut self.old.entries;
        let suffix = old
            .len()
            .checked_sub(self.count - index)
            .filter(|&j| j != index);
        for j in std::iter::once(index).chain(suffix) {
            let Some(entry) = old.get_mut(j) else {
                continue;
            };
            // An edit may have spent more of the global piece budget. On
            // a miss, let the ordinary pass choose the first diagnostic.
            if !entry
                .as_ref()
                .is_some_and(|(e, _)| e.pieces <= *budget && e.measure == measure && e.input == *p)
            {
                continue;
            }
            let (local, shaped) = entry.take().unwrap();
            *budget -= local.pieces;
            rows.extend(local.rows.iter().cloned().map(|mut r| {
                r.paragraph = index;
                r
            }));
            let len = local.length;
            self.next.push(local);
            self.old.reused += 1;
            return Ok((shaped, len));
        }
        let start = rows.len();
        let before = *budget;
        let (shaped, length) = prepare(p, index, shapers, geo, marker, budget, rows)?;
        self.next.push(Local {
            input: p.clone(),
            measure,
            rows: rows[start..].to_vec(),
            pieces: before - *budget,
            length,
        });
        Ok((shaped, length))
    }

    // Move the glyph buffers back into the cache only on success. On
    // failure consumed entries become misses, never partially updated hits.
    pub(super) fn finish(self, fonts: &[Data], shaped: Vec<Shaped>) {
        self.old.fonts = fonts.to_vec();
        self.old.entries = self.next.into_iter().zip(shaped).map(Some).collect();
    }
}
