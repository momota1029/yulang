//! Draw the same mathematical and typographic marks in both PDF entry points.
use super::{measure::Table, scene::Mark, texts::Texts};
use krilla::surface::Surface;
use krilla::{
    color::rgb,
    geom::{PathBuilder, Point},
    paint::{Fill, Stroke},
    text::{Font, GlyphId, KrillaGlyph},
};
pub struct Painter<'a> {
    pub texts: &'a Texts,
    pub bodies: &'a [Font],
    pub fonts: &'a [Font],
    pub tables: &'a [Table],
}

impl Painter<'_> {
    pub fn draw(
        &self,
        surface: &mut Surface<'_>,
        x: f32,
        y: f32,
        scale: f32,
        mark: Mark,
        ink: [u8; 3],
    ) -> bool {
        let fonts = self.fonts;
        let tables = self.tables;
        let [r, g, b] = ink;
        let mut fill = Fill::default();
        if ink != [0; 3] {
            fill.paint = rgb::Color::new(r, g, b).into();
        }
        match mark {
            Mark::Text(id, size) => {
                let Some((face, text, run)) = self.texts.runs.get(id) else {
                    return false;
                };
                surface.set_stroke(None);
                surface.set_fill(Some(fill));
                surface.draw_glyphs(
                    Point::from_xy(x, y),
                    &run.glyphs,
                    self.bodies[*face].clone(),
                    text,
                    size as f32 * scale,
                    false,
                );
            }
            Mark::Glyph(f, i, size) => {
                let g = tables[f].glyphs[i];
                let mut bytes = [0u8; 4];
                let text = g.symbol.encode_utf8(&mut bytes);
                let glyph = KrillaGlyph::new(
                    GlyphId::new(g.id.into()),
                    g.advance,
                    0.,
                    0.,
                    0.,
                    0..text.len(),
                    None,
                );
                surface.set_stroke(None);
                surface.set_fill(Some(fill));
                surface.draw_glyphs(
                    Point::from_xy(x, y),
                    &[glyph],
                    fonts[f].clone(),
                    text,
                    size as f32 * scale,
                    g.outline,
                );
            }
            Mark::Stroke(dx, dy, width) => {
                surface.set_fill(None);
                surface.set_stroke(Some(Stroke {
                    paint: fill.paint,
                    width: width as f32 * scale,
                    ..Stroke::default()
                }));
                let mut path = PathBuilder::new();
                path.move_to(x, y);
                path.line_to(x + dx as f32 * scale, y + dy as f32 * scale);
                if let Some(path) = path.finish() {
                    surface.draw_path(&path);
                } else {
                    return false;
                }
            }
        }
        true
    }
}
