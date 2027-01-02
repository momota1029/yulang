//! Draw the same mathematical and typographic marks in both PDF entry points.
use super::{
    measure::Table,
    panels::drawing::{Path, Segment},
    scene::{Cluster, Mark},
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
    pub optical: Option<&'a super::measure::optical::Designs>,
    #[cfg(not(target_family = "wasm"))]
    pub images: Option<&'a std::collections::BTreeMap<String, super::raster::Figure>>,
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
                             size: f64,
                             color,
                             turn: f64| {
            if turn != 0. {
                let (s, c) = (turn.to_radians() as f32).sin_cos();
                surface.push_transform(&krilla::geom::Transform::from_row(
                    c,
                    s,
                    -s,
                    c,
                    x * (1. - c) + y * s,
                    y * (1. - c) - x * s,
                ));
            }
            surface.set_stroke(None);
            surface.set_fill(Some(fill(color)));
            surface.draw_glyphs(
                Point::from_xy(x, y),
                &run.glyphs,
                self.bodies[face].clone(),
                source,
                (size * f64::from(scale)) as f32,
                false,
            );
            if turn != 0. {
                surface.pop();
            }
        };
        match mark {
            Mark::Rectangle([x, y, w, h], color) => {
                let Some(rect) = krilla::geom::Rect::from_xywh(x, y, w, h) else {
                    return false;
                };
                let mut path = PathBuilder::new();
                path.push_rect(rect);
                let Some(path) = path.finish() else {
                    return false;
                };
                surface.set_stroke(None);
                surface.set_fill(Some(fill(color)));
                surface.draw_path(&path);
            }
            #[cfg(not(target_family = "wasm"))]
            Mark::Image(panel) => {
                use krilla::geom::{Size, Transform};
                let Some(bitmap) = self.images.and_then(|m| m.get(&panel.name)) else {
                    return false;
                };
                let [x, y, width, height] = fit_image(panel, panel.origin(x, y), bitmap.size());
                let [l, t, r, b] = panel.viewport.map_or([0.; 4], |v| v.trim).map(f64::from);
                let (w, h) = (width / (1. - l - r), height / (1. - t - b));
                let Some(size) = Size::from_wh(w as f32, h as f32) else {
                    return false;
                };
                let clipped = l + t + r + b > 0.;
                if clipped {
                    let Some(rect) = krilla::geom::Rect::from_xywh(
                        x as f32,
                        y as f32,
                        width as f32,
                        height as f32,
                    ) else {
                        return false;
                    };
                    let mut path = PathBuilder::new();
                    path.push_rect(rect);
                    let Some(path) = path.finish() else {
                        return false;
                    };
                    surface.push_clip_path(&path, &krilla::paint::FillRule::NonZero);
                }
                surface.push_transform(&Transform::from_translate(
                    (x - l * w) as f32,
                    (y - t * h) as f32,
                ));
                bitmap.draw(surface, size);
                surface.pop();
                if clipped {
                    surface.pop();
                }
            }
            #[cfg(target_family = "wasm")]
            Mark::Image(_) => return false,
            Mark::Path(path) => return paint_path(surface, x, y, scale, path),
            Mark::Label(label) => draw_text(
                label.face,
                &label.text,
                &label.run,
                label.size,
                label.color,
                label.turn,
            ),
            Mark::Text(id, size) => {
                let Some((face, text, run)) = self.texts.runs.get(id) else {
                    return false;
                };
                draw_text(*face, text, run, f64::from(size), ink, 0.);
            }
            Mark::Glyph(f, i, size, cluster) => {
                let g = self.tables[f].glyphs[i];
                let (cluster, optical, [x, y]) =
                    cluster.resolve(self.optical, f, i, size, scale, [x, y]);
                let x = cluster.origin(x, scale);
                let id = optical.map_or(g.id, |(_, id)| id);
                let mut bytes = [0u8; 4];
                let text = cluster.symbol(g.symbol).encode_utf8(&mut bytes);
                let glyph = |advance| {
                    KrillaGlyph::new(
                        GlyphId::new(id.into()),
                        advance,
                        0.,
                        0.,
                        0.,
                        0..text.len(),
                        None,
                    )
                };
                // A common text range makes the three glyphs a single
                // ActualText span, so searching and copying keep … or ⋯.
                let mut stem = None;
                let mut paint = fill(ink);
                let stack_glyphs;
                let glyphs: &[KrillaGlyph] = match cluster {
                    Cluster::Stack(stack) => {
                        let top = stack.up as f32 / f32::from(size);
                        stack_glyphs = stack
                            .pieces()
                            .map(|(id, y)| {
                                KrillaGlyph::new(
                                    GlyphId::new(id.into()),
                                    0.,
                                    0.,
                                    top - y,
                                    0.,
                                    0..text.len(),
                                    None,
                                )
                            })
                            .collect::<Vec<_>>();
                        &stack_glyphs
                    }
                    Cluster::Single | Cluster::FallbackOffset(_) | Cluster::Extension { .. } => {
                        &[glyph(g.advance)]
                    }
                    Cluster::Brace(b) => {
                        if g.symbol != b.symbol()
                            || g.advance <= 0.
                            || !paint_path(surface, x, y, scale, &b.path(size, ink))
                        {
                            return false;
                        }
                        // Only the outline is visible. Keep the Unicode
                        // character over its full span for text selection.
                        paint.opacity = krilla::num::NormalizedF32::ZERO;
                        let em = f32::from(size);
                        stem = Some(krilla::geom::Transform::from_row(
                            b.width as f32 / (em * g.advance),
                            0.,
                            0.,
                            1.,
                            x,
                            y + g.ink_center() * em * scale,
                        ));
                        &[glyph(g.advance)]
                    }
                    Cluster::Ellipsis(..) => {
                        let step = cluster.step() / f32::from(size);
                        &[glyph(step), glyph(step), glyph(g.advance)]
                    }
                    Cluster::Bars {
                        height,
                        weight,
                        step,
                    } => {
                        let Some([l, b, r, t]) = self.tables[f].bar_bounds else {
                            return false;
                        };
                        if g.symbol != '|' {
                            return false;
                        }
                        let em = f32::from(size);
                        let sx = f32::from(weight) / (r - l);
                        let sy = height as f32 / (t - b);
                        stem = Some(krilla::geom::Transform::from_row(
                            sx / em,
                            0.,
                            0.,
                            sy / em,
                            x - 0.5 * (l + r) * sx * scale,
                            y + 0.5 * (b + t) * sy * scale,
                        ));
                        if step == 0 {
                            &[glyph(g.advance)]
                        } else {
                            &[glyph(f32::from(step) / sx), glyph(g.advance)]
                        }
                    }
                };
                surface.set_stroke(None);
                surface.set_fill(Some(paint));
                let origin = if let Some(matrix) = &stem {
                    surface.push_transform(matrix);
                    Point::from_xy(0., 0.)
                } else {
                    Point::from_xy(x, y)
                };
                surface.draw_glyphs(
                    origin,
                    glyphs,
                    if let Cluster::Stack(stack) = cluster {
                        self.bodies[stack.face].clone()
                    } else {
                        optical
                            .map_or_else(
                                || {
                                    self.tables[f]
                                        .script_at(i)
                                        .map_or(&self.fonts[f], |s| &s.font)
                                },
                                |(face, _)| &self.bodies[face],
                            )
                            .clone()
                    },
                    text,
                    size as f32 * scale,
                    g.outline,
                );
                if stem.is_some() {
                    surface.pop();
                }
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

// A slide image occupies the entire placement in absolute PDF points.
// The tiny display used to anchor its step supplies neither origin nor size.
#[cfg(not(target_family = "wasm"))]
pub(super) fn fit_image(
    panel: &super::scene::Image,
    (x, y): (f32, f32),
    (width, height): (u32, u32),
) -> [f64; 4] {
    if let Some(v) = panel.viewport {
        return v.destination((width, height));
    }
    let (w, h) = (f64::from(panel.width), f64::from(panel.height));
    let ratio = (w / f64::from(width)).min(h / f64::from(height));
    let (dw, dh) = (f64::from(width) * ratio, f64::from(height) * ratio);
    [
        f64::from(x) + (w - dw) / 2.,
        f64::from(y) + (h - dh) / 2.,
        dw,
        dh,
    ]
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
    let scale = f64::from(scale);
    surface.set_fill(path.fill.map(fill));
    surface.set_stroke((path.width != 0.).then(|| Stroke {
        paint: fill(path.ink).paint,
        width: (path.width * scale) as f32,
        line_join: LineJoin::Round,
        dash: path.dash.map(|[d, g]| StrokeDash {
            array: vec![(d * scale) as f32, (g * scale) as f32],
            offset: 0.,
        }),
        ..Stroke::default()
    }));

    let point = |[a, b]: [f64; 2]| {
        (
            (f64::from(x) + a * scale) as f32,
            (f64::from(y) + b * scale) as f32,
        )
    };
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
