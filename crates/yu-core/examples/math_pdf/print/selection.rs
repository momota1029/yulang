//! Text selection uses the clusters sent to the PDF, including generated
//! numbers. A source span may be absent or name an entire command.
use super::super::scene::{Cluster, Mark};
use super::{Draw, Edition, KrillaGlyph};

#[derive(PartialEq, serde::Serialize)]
pub struct Run(f32, f32, f32, f32, String);

#[derive(Default)]
struct Line {
    runs: Vec<Run>,
    advance: f32,
    turn: Option<(f32, f32, f32)>,
}

impl Line {
    fn push(&mut self, x: f32, y: f32, size: f32, width: f32, text: &str) {
        if text.is_empty() || size <= 0. || width <= 0. {
            return;
        }
        let (x, y) = if let Some((cx, cy, angle)) = self.turn {
            let (s, c) = angle.sin_cos();
            (
                cx + (x - cx) * c - (y - cy) * s,
                cy + (x - cx) * s + (y - cy) * c,
            )
        } else {
            (x, y)
        };
        // A run can use one horizontal scale only while its characters
        // have the same advance. Preserve kerning and gaps between boxes.
        if let Some(Run(left, baseline, em, total, value)) = self.runs.last_mut()
            && *baseline == y
            && *em == size
            && width == self.advance
            && (*left + *total - x).abs() < 0.001
        {
            value.push_str(text);
            *total = x + width - *left;
        } else {
            self.runs.push(Run(x, y, size, width, text.to_owned()));
        }
        self.advance = width;
    }

    fn text(&mut self, x: f32, y: f32, size: f32, glyphs: &[KrillaGlyph], text: &str) {
        self.label(x, y, size, glyphs, text, 0.);
    }

    fn label(
        &mut self,
        mut x: f32,
        mut y: f32,
        size: f32,
        mut glyphs: &[KrillaGlyph],
        text: &str,
        degrees: f64,
    ) {
        let (s, c) = if degrees == 0. {
            (0., 1.)
        } else {
            degrees.to_radians().sin_cos()
        };
        while let Some(first) = glyphs.first() {
            let count = glyphs
                .iter()
                .take_while(|g| g.text_range == first.text_range)
                .count();
            let width = glyphs[..count].iter().map(|g| g.x_advance).sum::<f32>() * size;
            self.push(x, y, size, width, &text[first.text_range.clone()]);
            x += width * c as f32;
            y += width * s as f32;
            glyphs = &glyphs[count..];
        }
    }
}

impl Edition {
    pub fn selection(&self, page: usize) -> Vec<Run> {
        let mut layer = Line::default();
        for cmd in self.pages.commands_on(page) {
            match cmd {
                Draw::Text(at, glyphs, _, text, size, ..) => layer.text(
                    at.x,
                    at.y,
                    *size,
                    &self.pages.glyphs[glyphs.clone()],
                    &self.pages.source[text.clone()],
                ),
                Draw::Object(id, x, y, size, _, expansion) => {
                    let scale = size / 1000.;
                    self.scene
                        .visit_placed(*id, [*x, *y], scale, |x, y, mark, _| match mark {
                            Mark::Text(i, n) => {
                                let (_, text, run) = &self.texts.runs[i];
                                layer.text(x, y, n as f32 * scale, &run.glyphs, text);
                            }
                            Mark::Glyph(f, i, n, cluster) => {
                                let g = self.tables[f].glyphs[i];
                                let em = n as f32 * scale;
                                let (cluster, _, [x, y]) = cluster.resolve(
                                    self.scene.optical.as_ref(),
                                    f,
                                    i,
                                    n,
                                    scale,
                                    [x, y],
                                );
                                let x = cluster.origin(x, scale);
                                // Keep tall delimiters on the math baseline
                                // for copying and searching.
                                let (x, y, advance) = if let Cluster::Bars { .. } = cluster {
                                    (
                                        x - 0.5 * em * g.advance,
                                        y + 0.25 * em,
                                        em * g.advance + cluster.step() * scale,
                                    )
                                } else if let Cluster::Stack(stack) = cluster {
                                    (x, y, stack.width as f32 * scale)
                                } else if let Cluster::Brace(b) = cluster {
                                    (x, y, b.width as f32 * scale)
                                } else {
                                    (x, y, em * g.advance + 2. * cluster.step() * scale)
                                };
                                layer.push(
                                    x,
                                    y,
                                    em,
                                    advance * (1. + f32::from(*expansion) / 1000.),
                                    cluster.symbol(g.symbol).encode_utf8(&mut [0; 4]),
                                );
                            }
                            Mark::Label(label) => layer.label(
                                x,
                                y,
                                (label.size * f64::from(scale)) as f32,
                                &label.run.glyphs,
                                &label.text,
                                label.turn,
                            ),
                            Mark::Stroke(..)
                            | Mark::Path(_)
                            | Mark::Image(_)
                            | Mark::Rectangle(..) => {}
                        });
                }
                Draw::Turn(at, angle) => {
                    layer.turn = (*angle != 0.).then_some((at.x, at.y, *angle))
                }
                Draw::Rule(..)
                | Draw::Link(..)
                | Draw::Web(..)
                | Draw::Path(..)
                | Draw::Ball(..) => {}
            }
        }
        layer.runs
    }
}
