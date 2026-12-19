//! Draw the same mathematical and typographic marks in both PDF entry points.
use super::{
    measure::Table,
    panels::drawing::{Path, Segment},
    scene::Mark,
    texts::Texts,
};
use krilla::surface::Surface;
use krilla::{
    color::rgb,
    geom::{PathBuilder, Point},
    paint::{Fill, LineJoin, Stroke, StrokeDash},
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
        let mut draw_text = |face: usize,
                             source: &str,
                             run: &yu_core::typeset::pdf::FormulaText,
                             size: i32,
                             color| {
            surface.set_stroke(None);
            surface.set_fill(Some(fill(color)));
            surface.draw_glyphs(
                Point::from_xy(x, y),
                &run.glyphs,
                self.bodies[face].clone(),
                source,
                size as f32 * scale,
                false,
            );
        };
        match mark {
            Mark::Path(path) => return paint_path(surface, x, y, scale, path),
            Mark::Label(label) => {
                draw_text(label.face, &label.text, &label.run, label.size, label.color)
            }
            Mark::Text(id, size) => {
                let Some((face, text, run)) = self.texts.runs.get(id) else {
                    return false;
                };
                draw_text(*face, text, run, i32::from(size), ink);
            }
            Mark::Glyph(f, i, size) => {
                let g = self.tables[f].glyphs[i];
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
                surface.set_fill(Some(fill(ink)));
                surface.draw_glyphs(
                    Point::from_xy(x, y),
                    &[glyph],
                    self.fonts[f].clone(),
                    text,
                    size as f32 * scale,
                    g.outline,
                );
            }
            Mark::Stroke(dx, dy, width) => {
                surface.set_fill(None);
                surface.set_stroke(Some(Stroke {
                    paint: fill(ink).paint,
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

fn fill(ink: [u8; 3]) -> Fill {
    let [r, g, b] = ink;
    let mut fill = Fill::default();
    if ink != [0; 3] {
        fill.paint = rgb::Color::new(r, g, b).into();
    }
    fill
}

fn paint_path(surface: &mut Surface<'_>, x: f32, y: f32, scale: f32, path: &Path) -> bool {
    surface.set_fill(path.fill.map(fill));
    surface.set_stroke((path.width != 0).then(|| Stroke {
        paint: fill(path.ink).paint,
        width: path.width as f32 * scale,
        line_join: LineJoin::Round,
        dash: path.dash.map(|[d, g]| StrokeDash {
            array: vec![d as f32 * scale, g as f32 * scale],
            offset: 0.,
        }),
        ..Stroke::default()
    }));

    let point = |[a, b]: [i32; 2]| (x + a as f32 * scale, y + b as f32 * scale);
    let mut builder = PathBuilder::new();
    for &step in &path.segments {
        match step {
            Segment::Move(p) => {
                let (u, v) = point(p);
                builder.move_to(u, v);
            }
            Segment::Line(p) => {
                let (u, v) = point(p);
                builder.line_to(u, v);
            }
            Segment::Cubic(a, b, end) => {
                let ((x1, y1), (x2, y2), (u, v)) = (point(a), point(b), point(end));
                builder.cubic_to(x1, y1, x2, y2, u, v);
            }
            Segment::Close => builder.close(),
        }
    }
    let Some(shape) = builder.finish() else {
        return false;
    };
    surface.draw_path(&shape);
    true
}
