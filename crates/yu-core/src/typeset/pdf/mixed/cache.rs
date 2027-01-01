//! Retain font-local word shapes and prepared paragraphs before pagination
//! adjusts baselines, swaps columns or attaches notes. Each row is local.
//! Match at both ends so one insertion does not discard the entire suffix.
use super::super::shape::WordShapes;
use super::{
    Data, Error, Geometry, NonZeroU32, Paragraph, Row, Shaper, book::TextFrame, prepare,
    runs::Shaped,
};

/// Keeps at most one generation of prepared lines. Dropping this value
/// releases both the paragraph data and the body fonts. No PDF is cached.
#[derive(Default)]
pub struct LineCache {
    fonts: Vec<Data>,
    words: Vec<WordShapes>,
    entries: Vec<Option<(Local, Shaped)>>,
    reused: usize,
}

impl LineCache {
    pub fn reused_paragraphs(&self) -> usize {
        self.reused
    }

    pub(super) fn begin<'a>(
        &'a mut self,
        fonts: &[Data],
        shapers: &mut [Shaper<'a, '_>],
        count: Option<usize>,
    ) -> Option<Pass<'a>> {
        let same_storage = self.fonts.len() == fonts.len()
            && self
                .fonts
                .iter()
                .zip(fonts)
                .all(|(a, b)| std::ptr::eq(a.as_ref(), b.as_ref()));
        if !same_storage {
            if self.fonts.len() != fonts.len()
                || self
                    .fonts
                    .iter()
                    .zip(fonts)
                    .any(|(a, b)| a.as_ref() != b.as_ref())
            {
                self.entries.clear();
                self.words.clear();
                self.words.resize_with(fonts.len(), WordShapes::default);
            }
            self.fonts = fonts.to_vec();
        }
        self.reused = 0;
        // Word keys are exact input slices of the same face. Even a
        // failed layout may safely leave successfully shaped words here.
        for (shaper, words) in shapers.iter_mut().zip(&mut self.words) {
            shaper.words = Some(words);
        }
        // Slide obstacles can change lines across paragraphs. Reuse
        // their words, never their prepared rows.
        let count = count?;
        Some(Pass {
            old: &mut self.entries,
            reused: &mut self.reused,
            next: Vec::with_capacity(count),
            count,
        })
    }
}

struct Local {
    input: Paragraph,
    measure: Measure,
    division_limit: u32,
    rows: Vec<Row>,
    pieces: usize,
    length: NonZeroU32,
}

#[derive(PartialEq)]
struct Measure {
    // Page-only settings may change without changing a single line.
    lines: super::book::BreakAlgorithm,
    line_settings: super::book::LineSettings,
    emergency_stretch: f32,
    microtype: super::book::Microtype,
    columns: u32,
    measure: f64,
    display_margin: u32,
    inline_margin: Option<u32>,
    display_shift: u32,
    list_inset: u32,
    size: f32,
    scale: f32,
    ascent: f32,
    descent: f32,
    frame: Option<TextFrame>,
}

pub(super) struct Pass<'a> {
    old: &'a mut Vec<Option<(Local, Shaped)>>,
    reused: &'a mut usize,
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
            lines: geo.breaks.lines,
            line_settings: geo.breaks.line_settings,
            emergency_stretch: geo.breaks.emergency_stretch,
            microtype: geo.breaks.microtype,
            columns: geo.width.get(),
            measure: geo.measure,
            display_margin: if p.display_math {
                geo.display_margin
            } else {
                0
            },
            display_shift: if p.display_math { geo.display_shift } else { 0 },
            inline_margin: if p.display_math {
                None
            } else {
                geo.inline_margin
            },
            list_inset: marker.map_or(0, |m| m.inset),
            size: geo.settings.size,
            scale: geo.scale,
            ascent: geo.ascent,
            descent: geo.descent,
            frame: geo.frame,
        };
        let division_limit = super::runs::division_limit(p, geo);
        let old = self.old.as_mut_slice();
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
            if !entry.as_ref().is_some_and(|(e, _)| {
                // The number of selected rows cannot bound competing
                // paths. In particular, relaxing a cap can make a better,
                // longer path possible. Each division needs a distinct
                // interior source boundary, so short inputs can still hit.
                let limits_match = e.division_limit == division_limit
                    || e.input.text.len().saturating_sub(1)
                        <= e.division_limit.min(division_limit) as usize;
                e.pieces <= *budget && limits_match && e.measure == measure && e.input == *p
            }) {
                continue;
            }
            let (local, shaped) = entry.take().unwrap();
            *budget -= local.pieces;
            rows.extend(local.rows.iter().cloned().map(|mut r| {
                r.paragraph = index;
                // Bind or release already-shaped word halves according to
                // this revision. Preserve a paragraph's own keep constraint.
                if r.divided_word {
                    r.page_penalty = geo.breaks.broken_penalty;
                    r.locked = p.keep_whole || r.page_penalty >= 10_000;
                }
                r
            }));
            let len = local.length;
            self.next.push(local);
            *self.reused += 1;
            return Ok((shaped, len));
        }
        let start = rows.len();
        let before = *budget;
        let (shaped, length) = prepare(p, index, shapers, geo, marker, budget, rows)?;
        self.next.push(Local {
            input: p.clone(),
            measure,
            division_limit,
            rows: rows[start..].to_vec(),
            pieces: before - *budget,
            length,
        });
        Ok((shaped, length))
    }

    // Move the glyph buffers back into the cache only on success. On
    // failure consumed entries become misses, never partially updated hits.
    pub(super) fn finish(self, shaped: Vec<Shaped>) {
        *self.old = self.next.into_iter().zip(shaped).map(Some).collect();
    }
}

#[test]
#[ignore = "set YUMARK_FONTS to the directory with the regular and bold HaranoAji fonts"]
fn word_shapes_follow_font_contents_and_new_offsets_without_reusing_slide_rows() {
    use super::Glyphs;
    let dir = std::path::PathBuf::from(std::env::var_os("YUMARK_FONTS").unwrap());
    let read = |name| -> Data { std::fs::read(dir.join(name)).unwrap().into() };
    let regular = read("HaranoAjiMincho-Regular.otf");
    let same = read("HaranoAjiMincho-Regular.otf");
    let other = read("HaranoAjiGothic-Medium.otf");
    let mut cache = LineCache::default();
    let mut check = |font: Data, offset, lines, hits| {
        let fonts = [font];
        let mut shapers = [Shaper::new(fonts[0].as_ref()).unwrap()];
        let pass = cache.begin(&fonts, &mut shapers, lines);
        assert_eq!(pass.is_some(), lines.is_some());
        let mut warm = Glyphs::default();
        let mut cold = Glyphs::default();
        let mut fresh = Shaper::new(fonts[0].as_ref()).unwrap();
        let text = String::from("office");
        let width = shapers[0].append(&mut warm, 2, offset, &text).unwrap();
        assert_eq!(width, fresh.append(&mut cold, 2, offset, &text).unwrap());
        assert_eq!(warm.ends, cold.ends);
        assert_eq!(warm.items.len(), cold.items.len());
        for (g, expected) in warm.items.iter().zip(&cold.items) {
            assert_eq!(g.glyph_id, expected.glyph_id);
            assert_eq!(g.text_range, expected.text_range);
            assert_eq!(g.x_advance, expected.x_advance);
            assert_eq!(g.x_offset, expected.x_offset);
            assert_eq!(g.y_offset, expected.y_offset);
        }
        assert_eq!(warm.items[0].text_range.start, offset);
        assert_eq!(shapers[0].words.as_ref().unwrap().hits, hits);
        if let Some(pass) = pass {
            pass.finish(Vec::new());
        }
    };
    check(regular.clone(), 0, Some(0), 0);
    check(regular, "編集後".len(), None, 1);
    check(same, 2, None, 2);
    check(other.clone(), 5, None, 0);
    check(other, 12, Some(0), 1);
}
