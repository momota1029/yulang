//! One shaper per font. Cache identical pieces, including frequently
//! repeated ideographs. The output retains paragraph-relative byte spans.
use super::Error;
use krilla::text::{GlyphId, KrillaGlyph};
use rustybuzz::{Direction, Face, UnicodeBuffer};
use std::collections::HashMap;

pub(super) struct Shaper<'font, 'text> {
    pub face: Face<'font>,
    bounds: HashMap<u16, Option<rustybuzz::ttf_parser::Rect>>,
    cache: HashMap<&'text str, Vec<(KrillaGlyph, u32)>>,
}

#[derive(Default)]
pub(super) struct Glyphs {
    pub items: Vec<KrillaGlyph>,
    pub trim_open: bool,
    // Integer pen position after each glyph, before rounding to PDF points.
    pub(super) ends: Vec<u64>,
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
            cache: HashMap::new(),
            bounds: HashMap::new(),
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
            shape(&self.face, 0, 0, text).map_err(|e| Error::Furniture(format!("{e:?}")))?;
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
        let run = match self.cache.entry(text) {
            std::collections::hash_map::Entry::Occupied(e) => e.into_mut(),
            std::collections::hash_map::Entry::Vacant(e) => {
                e.insert(shape(&self.face, paragraph, offset, text)?)
            }
        };
        let before = target.ends.last().copied().unwrap_or(0);
        let mut pos = before;
        for (glyph, advance) in run {
            let mut item = glyph.clone();
            item.text_range.start += offset;
            item.text_range.end += offset;
            pos = pos.checked_add(*advance as u64).ok_or(Error::Overflow)?;
            target.items.push(item);
            target.ends.push(pos);
        }
        usize::try_from(pos - before).map_err(|_| Error::Overflow)
    }
}

fn shape(
    face: &Face<'_>,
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
    let shaped = rustybuzz::shape(face, &[], buffer);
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

impl FormulaText {
    pub fn measure(bytes: &[u8], text: &str) -> Result<Self, Error> {
        let face = Face::from_slice(bytes, 0).ok_or(Error::Font)?;
        let units = face.units_per_em() as u64;
        let mut width = 0u64;
        let mut up = 0;
        let mut down = 0;
        let mut glyphs = Vec::new();
        for (g, advance) in shape(&face, 0, 0, text)? {
            width += u64::from(advance);
            if let Some(rect) =
                face.glyph_bounding_box(rustybuzz::ttf_parser::GlyphId(g.glyph_id.to_u32() as u16))
            {
                let dy = (g.y_offset * units as f32).round() as i32;
                up = up.max(i32::from(rect.y_max) + dy);
                down = down.max(-i32::from(rect.y_min) - dy);
            }
            glyphs.push(g);
        }
        let em = |v: u64| (v * 1000).div_ceil(units);
        Ok(Self {
            glyphs,
            width: em(width),
            up: em(up as u64),
            down: em(down as u64),
        })
    }
}
