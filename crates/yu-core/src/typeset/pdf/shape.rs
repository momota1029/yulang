//! One shaper per font. Cache identical pieces, including frequently
//! repeated ideographs. The output retains paragraph-relative byte spans.
use super::Error;
use krilla::text::{GlyphId, KrillaGlyph};
use rustybuzz::{Direction, Face, UnicodeBuffer};
use std::collections::HashMap;

pub(super) struct Shaper<'font, 'text> {
    pub face: Face<'font>,
    plans: Plans,
    bounds: HashMap<u16, Option<rustybuzz::ttf_parser::Rect>>,
    cache: HashMap<&'text str, Vec<(KrillaGlyph, u32)>>,
    pub(super) words: Option<&'font mut WordShapes>,
}

#[derive(Default)]
pub(super) struct Glyphs {
    pub items: Vec<KrillaGlyph>,
    pub trim_open: bool,
    // Integer pen position after each glyph, before rounding to PDF points.
    pub(super) ends: Vec<u64>,
    // Fractional part lost when fitting pTeX text to the integer layout grid.
    pub(super) residual: Vec<f32>,
    pub(super) gaps: Vec<super::spacing::Gap>,
}

impl Glyphs {
    pub fn position(&self, i: usize) -> u64 {
        if i == 0 { 0 } else { self.ends[i - 1] }
    }
    pub fn boundary(&self, byte: usize) -> Option<usize> {
        let i = self.items.partition_point(|g| g.text_range.start < byte);
        (i == 0 || self.items[i - 1].text_range.end <= byte).then_some(i)
    }
}

impl<'font, 'text> Shaper<'font, 'text> {
    pub fn new(bytes: &'font [u8]) -> Result<Self, Error> {
        let face = Face::from_slice(bytes, 0).ok_or(Error::Font)?;
        Ok(Self {
            face,
            plans: Plans::default(),
            cache: HashMap::new(),
            bounds: HashMap::new(),
            words: None,
        })
    }

    // Cache unscaled outlines per face. A mark can be positioned differently
    // on each occurrence, even when the glyph and point size are identical.
    pub fn ink(&mut self, g: &KrillaGlyph, size: f32) -> (u64, u64) {
        let id = g.glyph_id.to_u32() as u16;
        let rect = self.bounds.entry(id).or_insert_with(|| {
            self.face
                .glyph_bounding_box(rustybuzz::ttf_parser::GlyphId(id))
        });
        let Some(r) = rect else { return (0, 0) };
        let units = self.face.units_per_em();
        let dy = (g.y_offset * units as f32).round();
        let height = |y: f32| {
            (f64::from(y.max(0.)) * f64::from(size) * 1000. / f64::from(units)).ceil() as u64
        };
        (
            height(f32::from(r.y_max) + dy),
            height(-f32::from(r.y_min) - dy),
        )
    }

    pub fn label(&self, text: &str) -> Result<(Vec<KrillaGlyph>, u64), Error> {
        let shaped =
            shape(&self.face, None, 0, 0, text).map_err(|e| Error::Furniture(format!("{e:?}")))?;
        let width = shaped.iter().map(|(_, a)| u64::from(*a)).sum();
        Ok((shaped.into_iter().map(|(g, _)| g).collect(), width))
    }

    pub fn append(
        &mut self,
        target: &mut Glyphs,
        paragraph: usize,
        offset: usize,
        text: &'text str,
    ) -> Result<usize, Error> {
        if text.is_empty() {
            return Ok(0);
        }
        // Keep the original piece intact. The shaper may apply kerning
        // or ligatures across bytes within it. Scaling remains per run.
        if let Some(words) = &mut self.words
            && text.len() <= 64
            && text.is_ascii()
            && text.bytes().any(|b| b.is_ascii_alphabetic())
        {
            if let Some(run) = words.get(text) {
                return target.append(run, offset);
            }
            let run = shape(&self.face, Some(&mut self.plans), paragraph, offset, text)?;
            let width = target.append(&run, offset)?;
            words.insert(text, run);
            return Ok(width);
        }
        let run = match self.cache.entry(text) {
            std::collections::hash_map::Entry::Occupied(e) => e.into_mut(),
            std::collections::hash_map::Entry::Vacant(e) => e.insert(shape(
                &self.face,
                Some(&mut self.plans),
                paragraph,
                offset,
                text,
            )?),
        };
        target.append(run, offset)
    }
}

impl Glyphs {
    fn append(&mut self, run: &[(KrillaGlyph, u32)], offset: usize) -> Result<usize, Error> {
        let before = self.ends.last().copied().unwrap_or(0);
        let mut pos = before;
        for (glyph, advance) in run {
            let mut item = glyph.clone();
            item.text_range.start += offset;
            item.text_range.end += offset;
            pos = pos.checked_add(*advance as u64).ok_or(Error::Overflow)?;
            self.items.push(item);
            self.ends.push(pos);
        }
        usize::try_from(pos - before).map_err(|_| Error::Overflow)
    }
}

// The borrowed map above still handles one-shot layouts, ideographs and
// large pieces. For short words retain two bounded batches per font. A
// rotation evicts old keys in bulk without touching the other batch.
type Batch = HashMap<Box<str>, Vec<(KrillaGlyph, u32)>>;
const MAX_WORDS: usize = 1024;
const MAX_GLYPHS: usize = 8192;

#[derive(Default)]
pub(super) struct WordShapes {
    current: Batch,
    previous: Batch,
    glyphs: usize,
    #[cfg(test)]
    pub hits: usize,
}

impl WordShapes {
    fn get(&mut self, text: &str) -> Option<&[(KrillaGlyph, u32)]> {
        let run = self.current.get(text).or_else(|| self.previous.get(text))?;
        #[cfg(test)]
        {
            self.hits += 1;
        }
        Some(run)
    }

    fn insert(&mut self, text: &str, run: Vec<(KrillaGlyph, u32)>) {
        if run.len() > MAX_GLYPHS {
            return;
        }
        if self.current.len() == MAX_WORDS || self.glyphs + run.len() > MAX_GLYPHS {
            std::mem::swap(&mut self.previous, &mut self.current);
            self.current.clear();
            self.glyphs = 0;
        }
        self.glyphs += run.len();
        self.current.insert(text.into(), run);
    }
}

// A Shaper owns one immutable face. Paragraph runs use left-to-right
// direction (checked below), no explicit language and no user features.
// Bound the number of plans even for a manuscript with many scripts.
#[derive(Default)]
struct Plans(Vec<(rustybuzz::Script, rustybuzz::ShapePlan)>);

impl Plans {
    fn get(&mut self, face: &Face<'_>, buffer: &UnicodeBuffer) -> Option<&rustybuzz::ShapePlan> {
        let script = buffer.script();
        // An undetermined script can mean None in the original buffer.
        // Let rustybuzz preserve that distinction when building its plan.
        if script == rustybuzz::script::UNKNOWN || buffer.language().is_some() {
            return None;
        }
        if let Some(i) = self.0.iter().position(|(s, _)| *s == script) {
            return Some(&self.0[i].1);
        }
        if self.0.len() == 8 {
            return None;
        }
        let plan = rustybuzz::ShapePlan::new(face, buffer.direction(), Some(script), None, &[]);
        self.0.push((script, plan));
        Some(&self.0.last()?.1)
    }
}

fn shape(
    face: &Face<'_>,
    plans: Option<&mut Plans>,
    paragraph: usize,
    offset: usize,
    text: &str,
) -> Result<Vec<(KrillaGlyph, u32)>, Error> {
    if text.len() > u32::MAX as usize {
        return Err(Error::Overflow);
    }
    let mut buffer = UnicodeBuffer::new();
    buffer.push_str(text);
    buffer.guess_segment_properties();
    if buffer.direction() != Direction::LeftToRight {
        return Err(Error::Direction {
            paragraph,
            byte: offset,
        });
    }
    let shaped = match plans.and_then(|p| p.get(face, &buffer)) {
        Some(plan) => rustybuzz::shape_with_plan(face, plan, buffer),
        None => rustybuzz::shape(face, &[], buffer),
    };
    let infos = shaped.glyph_infos();
    let pos = shaped.glyph_positions();
    let units = face.units_per_em() as f32;
    let mut glyphs = Vec::with_capacity(infos.len());
    let mut i = 0;
    while i < infos.len() {
        let start = infos[i].cluster as usize;
        let mut j = i + 1;
        while j < infos.len() && infos[j].cluster == infos[i].cluster {
            j += 1;
        }
        let end = infos.get(j).map_or(text.len(), |g| g.cluster as usize);
        for k in i..j {
            let id = infos[k].glyph_id;
            if id == 0 {
                return Err(Error::MissingGlyph {
                    paragraph,
                    bytes: offset + start..offset + end,
                    text: text[start..end].to_owned(),
                });
            }
            let p = pos[k];
            if p.x_advance < 0 || p.y_advance != 0 {
                return Err(Error::Direction {
                    paragraph,
                    byte: offset + start,
                });
            }
            glyphs.push((
                KrillaGlyph::new(
                    GlyphId::new(id),
                    p.x_advance as f32 / units,
                    p.x_offset as f32 / units,
                    p.y_offset as f32 / units,
                    0.,
                    start..end,
                    None,
                ),
                p.x_advance as u32,
            ));
        }
        i = j;
    }
    Ok(glyphs)
}

/// One unbreakable run of text inside a formula. Width and vertical extents
/// are in thousandths of the surrounding em, prior to script scaling.
pub struct FormulaText {
    pub glyphs: Vec<KrillaGlyph>,
    pub width: u64,
    pub up: u64,
    pub down: u64,
}

/// Measure independent formula literals and drawing labels from one face.
/// Reuse the font and script plans, never a previous label's text ranges.
pub struct FormulaShaper<'font> {
    face: Face<'font>,
    plans: Plans,
    bounds: HashMap<u16, Option<rustybuzz::ttf_parser::Rect>>,
}

impl<'font> FormulaShaper<'font> {
    pub fn new(bytes: &'font [u8]) -> Result<Self, Error> {
        Ok(Self {
            face: Face::from_slice(bytes, 0).ok_or(Error::Font)?,
            plans: Plans::default(),
            bounds: HashMap::new(),
        })
    }

    pub fn measure(&mut self, text: &str) -> Result<FormulaText, Error> {
        let face = &self.face;
        let run = shape(face, Some(&mut self.plans), 0, 0, text)?;
        Ok(FormulaText::from_run(face, run, |id| {
            *self
                .bounds
                .entry(id)
                .or_insert_with(|| face.glyph_bounding_box(rustybuzz::ttf_parser::GlyphId(id)))
        }))
    }
}

impl FormulaText {
    pub fn measure(bytes: &[u8], text: &str) -> Result<Self, Error> {
        let face = Face::from_slice(bytes, 0).ok_or(Error::Font)?;
        let run = shape(&face, None, 0, 0, text)?;
        Ok(Self::from_run(&face, run, |id| {
            face.glyph_bounding_box(rustybuzz::ttf_parser::GlyphId(id))
        }))
    }

    fn from_run(
        face: &Face<'_>,
        run: Vec<(KrillaGlyph, u32)>,
        mut bounds: impl FnMut(u16) -> Option<rustybuzz::ttf_parser::Rect>,
    ) -> Self {
        let units = face.units_per_em() as u64;
        let mut width = 0u64;
        let mut up = 0;
        let mut down = 0;
        let mut glyphs = Vec::with_capacity(run.len());
        for (g, advance) in run {
            width += u64::from(advance);
            if let Some(rect) = bounds(g.glyph_id.to_u32() as u16) {
                let dy = (g.y_offset * units as f32).round() as i32;
                up = up.max(i32::from(rect.y_max) + dy);
                down = down.max(-i32::from(rect.y_min) - dy);
            }
            glyphs.push(g);
        }
        let em = |v: u64| (v * 1000).div_ceil(units);
        Self {
            glyphs,
            width: em(width),
            up: em(up as u64),
            down: em(down as u64),
        }
    }
}

#[test]
fn word_shapes_evict_in_bounded_batches() {
    let mut words = WordShapes::default();
    let glyph = KrillaGlyph::new(GlyphId::new(4), 1., 0., 0., 0., 0..1, None);
    for i in 0..=MAX_WORDS * 2 {
        words.insert(&format!("word{i}"), vec![(glyph.clone(), 20)]);
    }
    assert!(words.get("word0").is_none());
    assert!(words.get(&format!("word{MAX_WORDS}")).is_some());
    assert_eq!(words.current.len(), 1);
    assert_eq!(words.previous.len(), MAX_WORDS);
    words.insert("long", vec![(glyph.clone(), 20); MAX_GLYPHS]);
    words.insert("x", vec![(glyph, 20)]);
    assert_eq!(words.current.len(), 1);
    assert_eq!(words.previous.len(), 1);
    assert_eq!(words.get("long").unwrap().len(), MAX_GLYPHS);
}

#[test]
#[ignore = "set YUMARK_FONTS to the directory with the regular and bold HaranoAji fonts"]
fn plans_match_cold_shaping_across_scripts_and_offsets() {
    let dir = std::path::PathBuf::from(std::env::var_os("YUMARK_FONTS").unwrap());
    for font in ["HaranoAjiMincho-Regular.otf", "HaranoAjiGothic-Medium.otf"] {
        let bytes = std::fs::read(dir.join(font)).unwrap();
        let mut shaper = Shaper::new(&bytes).unwrap();
        let mut actual = Glyphs::default();
        let mut expected = Glyphs::default();
        let mut start = 12;
        for piece in [
            "日",
            "本",
            "。",
            "office",
            "あ",
            "漢",
            "ヨ",
            "AV",
            "か\u{3099}",
            "A",
            "日",
        ] {
            let cold = shape(&shaper.face, None, 2, start, piece).unwrap();
            let width = expected.append(&cold, start).unwrap();
            assert_eq!(shaper.append(&mut actual, 2, start, piece).unwrap(), width);
            start += piece.len();
        }
        assert_eq!(shaper.plans.0.len(), 4);
        assert_eq!(actual.ends, expected.ends);
        assert_eq!(actual.items.len(), expected.items.len());
        for (g, other) in actual.items.iter().zip(&expected.items) {
            assert_eq!(g.glyph_id, other.glyph_id);
            assert_eq!(g.text_range, other.text_range);
            assert_eq!(g.x_advance, other.x_advance);
            assert_eq!(g.x_offset, other.x_offset);
            assert_eq!(g.y_offset, other.y_offset);
        }
        assert!(matches!(
            shaper.append(&mut actual, 2, start, "אב"),
            Err(Error::Direction { paragraph: 2, byte }) if byte == start
        ));
    }
}

#[test]
#[ignore = "set YUMARK_FONTS to the directory with the regular and bold HaranoAji fonts"]
fn formula_shaper_preserves_metrics_clusters_and_errors_across_labels() {
    let dir = std::path::PathBuf::from(std::env::var_os("YUMARK_FONTS").unwrap());
    for font in ["HaranoAjiMincho-Regular.otf", "HaranoAjiGothic-Medium.otf"] {
        let bytes = std::fs::read(dir.join(font)).unwrap();
        let mut shaper = FormulaShaper::new(&bytes).unwrap();
        for text in [
            "",
            "AV",
            "距離 15 度",
            "軌跡",
            "か\u{3099}",
            "office",
            " ",
            "אב",
            "\u{10ffff}",
            "AV",
        ] {
            let expected = FormulaText::measure(&bytes, text);
            let actual = shaper.measure(text);
            match (actual, expected) {
                (Ok(a), Ok(b)) => {
                    assert_eq!((a.width, a.up, a.down), (b.width, b.up, b.down));
                    assert_eq!(a.glyphs.len(), b.glyphs.len());
                    for (g, h) in a.glyphs.iter().zip(&b.glyphs) {
                        assert_eq!(g.glyph_id, h.glyph_id);
                        assert_eq!(g.text_range, h.text_range);
                        assert_eq!(
                            (g.x_advance, g.x_offset, g.y_offset),
                            (h.x_advance, h.x_offset, h.y_offset)
                        );
                    }
                }
                (Err(a), Err(b)) => assert_eq!(format!("{a:?}"), format!("{b:?}")),
                _ => panic!("inconsistent label {text:?} for {font}"),
            }
        }
        assert!(shaper.plans.0.len() > 1);
    }
}
