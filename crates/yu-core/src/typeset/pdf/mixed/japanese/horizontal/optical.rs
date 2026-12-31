//! Optical adjustment for the ordinary text of AMS articles. The search
//! and the final packing have different jobs: first ask whether the
//! available font stretch can make a line feasible, then round the chosen
//! line's expansion and distribute the residual to real word spaces.
use super::super::super::{book::Microtype, latin};
use super::{Boundary, Content, Glyphs, Metric, Paragraph, SpaceBox};

// The standard non-selective pdfTeX setting for Latin Modern. Each step
// is one thousandth. Monospaced text and unmarked boxes keep their widths.
const LIMIT: f64 = 20.;

#[derive(Default)]
struct Glyph {
    width: f64,
    sum: f64,
    left: f64,
    right: f64,
    hyphen: f64,
}

pub(super) struct Optics(Vec<Glyph>);

impl Optics {
    pub(super) fn new(
        mode: Microtype,
        p: &Paragraph,
        g: &Glyphs,
        owners: &[usize],
        metrics: &[Metric],
        em: &impl Fn(usize) -> f64,
        unit: f32,
        indented: bool,
    ) -> Self {
        // Ordinary Latin article paragraphs use the same TFM faces
        // as amsart, with the js-v1 page model and class dimensions.
        let article = p.composition.enabled && !p.composition.xe && p.slide.is_none();
        if mode == Microtype::default() || !(p.article_ink || article) {
            return Self(Vec::new());
        }
        let mut sum = 0.;
        let mut glyphs = Vec::with_capacity(g.items.len());
        for (k, item) in g.items.iter().enumerate() {
            if p.in_fixed_label(item.text_range.start) {
                glyphs.push(Glyph {
                    sum,
                    ..Glyph::default()
                });
                continue;
            }
            let text = &p.text[item.text_range.clone()];
            let run = &p.runs[owners[k]];
            let mut entry = Glyph::default();
            if let Content::Object(obj) = run.content
                && let Some(ink) = p.inline_ink.get(obj.id, run.size)
            {
                if mode.protrusion {
                    let [left, right] = ink.margins(obj.width, em(k) * f64::from(unit));
                    let scale = em(k) / 10_000.;
                    if k > 0 || !indented {
                        entry.left = f64::from(left) * scale
                    }
                    entry.right = f64::from(right) * scale;
                }
                if mode.expansion {
                    // Internal glue was measured separately. Only the roman
                    // characters of the nucleus participate in font expansion.
                    entry.width = f64::from(ink.width) * em(k) / 1000.;
                    sum += entry.width;
                }
            } else if run.content == Content::Text
                && let Some(face) = latin::metric_face(p, run.face)
                && !matches!(text, " " | "\u{a0}" | "\n" | "\t")
            {
                if mode.protrusion {
                    let [left, right, hyphen] =
                        latin::protrusion(face, text, em(k) * f64::from(unit));
                    let scale = em(k) / 10_000.;
                    if k > 0 || !indented {
                        entry.left = f64::from(left) * scale;
                    }
                    entry.right = f64::from(right) * scale;
                    entry.hyphen = f64::from(hyphen) * scale;
                }
                // pdfTeX can see the last parenthesis inside an equation
                // reference for protrusion, even though the box is packed.
                if mode.expansion && latin::expandable(face) && !run.boxed_reference() {
                    entry.width = metrics[k].after.width;
                    sum += entry.width;
                }
            }
            entry.sum = sum;
            glyphs.push(entry);
        }
        Self(glyphs)
    }

    pub(super) fn line(&self, start: usize, end: &Boundary) -> Option<Measure> {
        let first = self.0.get(start)?;
        let last = self.0.get(end.visible - 1)?;
        let mut width = last.sum - (first.sum - first.width);
        let right = if end.dash.is_some() {
            // A dictionary hyphen is part of this one candidate only.
            // Boundary::trim includes its negated width.
            if last.width > 0. {
                width -= end.trim;
            }
            last.hyphen
        } else {
            last.right
        };
        Some(Measure {
            left: first.left,
            margins: first.left + right,
            width,
        })
    }

    pub(super) fn extra(&self, index: usize, amount: i8) -> f64 {
        if amount == 0 {
            0.
        } else {
            self.0[index].width * f64::from(amount) / 1000.
        }
    }
}

pub(super) struct Measure {
    left: f64,
    margins: f64,
    width: f64,
}

impl Measure {
    pub(super) fn shortfall(&self, slack: f64, final_line: bool) -> f64 {
        // In pdfTeX's total_pw the last candidate ends in \parfillskip.
        // Its nonzero glue hides the last glyph from find_protchar_right.
        // post_line_break later looks past that glue when packing the line.
        let remaining = slack + if final_line { self.left } else { self.margins };
        let unit = self.width / 1000.;
        // pdfTeX charges half a step when the line can be set using
        // expansion alone. This matters near a fitness threshold.
        let capacity = unit * LIMIT;
        if remaining == 0. {
            0.
        } else if capacity > remaining.abs() {
            remaining.signum() * unit * 0.5
        } else {
            remaining - remaining.signum() * capacity
        }
    }

    /// Return the position of the left margin, horizontal expansion,
    /// final glue ratio and logical width (excluding the two overhangs).
    pub(super) fn pack(&self, mut total: SpaceBox, target: f64, fill: bool) -> (f32, i8, f64, f64) {
        total.width -= self.margins;
        let slack = target - total.width;
        let free = fill && slack >= 0.;
        let amount = if self.width > 0. && !free {
            let fraction = (slack * 1_000_000. / (LIMIT * self.width)).round();
            (fraction * LIMIT / 1000.).round().clamp(-LIMIT, LIMIT) as i8
        } else {
            0
        };
        total.width += self.width * f64::from(amount) / 1000.;
        let rest = target - total.width;
        let ratio = if free {
            0.
        } else if rest < 0. && total.shrink > 0. {
            (rest / total.shrink).max(-1.)
        } else if rest > 0. && total.stretch > 0. {
            rest / total.stretch
        } else {
            0.
        };
        (self.left as f32, amount, ratio, total.at(ratio))
    }
}

#[test]
fn quantized_text_stretch_uses_actual_glue_and_leaves_short_final_lines_alone() {
    let line = Measure {
        left: 0.25,
        margins: 1.,
        width: 250.,
    };
    let glue = SpaceBox {
        width: 310.,
        stretch: 20.,
        shrink: 10.,
    };
    assert_eq!(line.shortfall(0., false), 0.125);
    assert_eq!(line.shortfall(-10., false), -4.);
    assert_eq!(line.shortfall(-10., true), -4.75);
    let (left, amount, ratio, used) = line.pack(glue, 311.45, false);
    assert_eq!((left, amount), (0.25, 10));
    assert!((ratio + 0.005).abs() < 1e-8);
    assert!((used - 311.45).abs() < 1e-8);
    assert_eq!(line.pack(glue, 350., true), (0.25, 0, 0., 309.));
    assert_eq!(line.pack(glue, 315., false), (0.25, 20, 0.05, 315.));
    assert_eq!(line.pack(glue, 303., true), (0.25, -20, -0.1, 303.));
}
