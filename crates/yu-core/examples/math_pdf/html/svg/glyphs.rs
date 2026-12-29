//! SVG draws either directly from measured faces at publication or
//! from the same glyph paths and advances retained for an editable page.
use super::{Face, GlyphId, Path, Renderer};
use serde::{Deserialize, Serialize};
use std::borrow::Cow;
pub(super) type Key = (usize, u16);

#[derive(Serialize, Deserialize, Clone, Copy)]
pub(super) struct Positioned {
    pub key: Key,
    pub dx: f32,
    pub dy: f32,
    pub advance: f32,
}

pub(super) trait Glyphs {
    fn symbol(&self, index: usize) -> Key;
    fn text(&self, index: usize) -> impl Iterator<Item = Positioned>;
    fn outline(&self, glyph: Key) -> Result<(u16, Cow<'_, str>), ()>;
}

pub(super) struct Faces<'a> {
    renderer: &'a Renderer,
    faces: Vec<Option<Face<'a>>>,
    script: usize,
}

impl<'a> Faces<'a> {
    pub fn new(renderer: &'a Renderer) -> Self {
        let mut faces = vec![Face::parse(&renderer.math, 0).ok()];
        faces.extend(
            renderer
                .bodies
                .iter()
                .map(|font| Face::parse(font.as_ref().ok()?, 0).ok()),
        );
        let script = faces.len();
        if let Some(face) = &renderer.table.script {
            faces.push(Face::parse(face.data.as_ref(), 0).ok());
        }
        Self {
            renderer,
            faces,
            script,
        }
    }
}

impl Glyphs for Faces<'_> {
    fn symbol(&self, slot: usize) -> Key {
        let table = &self.renderer.table;
        let face = if table.script_at(slot).is_some() {
            self.script
        } else {
            0
        };
        (face, table.glyphs[slot].id)
    }

    fn text(&self, index: usize) -> impl Iterator<Item = Positioned> {
        let (face, _, run) = &self.renderer.texts.runs[index];
        run.glyphs.iter().map(move |g| Positioned {
            key: (face + 1, g.glyph_id.to_u32() as u16),
            dx: g.x_offset,
            dy: g.y_offset,
            advance: g.x_advance,
        })
    }

    fn outline(&self, (slot, id): Key) -> Result<(u16, Cow<'_, str>), ()> {
        let face = self.faces.get(slot).and_then(Option::as_ref).ok_or(())?;
        let mut path = Path(String::new());
        let glyph = GlyphId(id);
        // A space in shaped text can have an advance but no ink.
        if face.outline_glyph(glyph, &mut path).is_none()
            && (slot == 0 || face.glyph_bounding_box(glyph).is_some())
        {
            return Err(());
        }
        Ok((face.units_per_em(), Cow::Owned(path.0)))
    }
}
