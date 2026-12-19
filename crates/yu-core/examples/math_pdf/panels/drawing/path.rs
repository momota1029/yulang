use super::{Fields, Ink, SvgNumber};
use std::fmt;

pub struct Path {
    pub width: f64,
    pub ink: Ink,
    pub fill: Option<Ink>,
    pub dash: Option<[f64; 2]>,
    pub segments: Vec<Segment>,
}

#[derive(Clone, Copy)]
pub enum Segment {
    Move([f64; 2]),
    Line([f64; 2]),
    Cubic([f64; 2], [f64; 2], [f64; 2]),
    Close,
}

impl Path {
    pub(super) fn read(
        mut f: Fields<'_>,
        size: [f64; 2],
        remaining: &mut usize,
    ) -> Result<Self, &'static str> {
        let width = f.number(true)?;
        let ink = f.color()?;
        let fill = if let Some(rest) = f.0.strip_prefix("-1 -1 -1 ") {
            f.0 = rest;
            None
        } else {
            Some(f.color()?)
        };
        if fill.is_none() && width == 0. {
            return Err("drawing path needs a stroke or fill");
        }
        let dash = match [f.number(true)?, f.number(true)?] {
            [0., 0.] => None,
            [a, b] if a > 0. && b > 0. && width > 0. => Some([a, b]),
            _ => return Err("invalid drawing dash"),
        };
        let radius = width / 2.;
        let check = |p: [f64; 2]| {
            for (value, bound) in p.into_iter().zip(size) {
                if !inside(value, radius, bound) {
                    return Err("path outside drawing");
                }
            }
            Ok(p)
        };

        let mut segments = Vec::new();
        let mut current = None;
        let mut visible = false;
        while !f.0.is_empty() {
            let segment = match (f.word()?, current) {
                ("M", _) => {
                    if current.is_some() && !visible {
                        return Err("empty drawing subpath");
                    }
                    visible = false;
                    let p = check(f.point()?)?;
                    current = Some(p);
                    segments.push(Segment::Move(p));
                    continue;
                }
                ("L", Some(from)) => {
                    let p = check(f.point()?)?;
                    visible |= p != from;
                    current = Some(p);
                    Segment::Line(p)
                }
                ("C", Some(from)) => {
                    let (a, b, to) = (f.point()?, f.point()?, check(f.point()?)?);
                    for i in 0..2 {
                        if !fits([from[i], a[i], b[i], to[i]], radius, size[i]) {
                            return Err("curve outside drawing");
                        }
                    }
                    visible |= from != a || a != b || b != to;
                    current = Some(to);
                    Segment::Cubic(a, b, to)
                }
                ("Z", Some(_)) if visible => {
                    current = None;
                    Segment::Close
                }
                _ => return Err("invalid drawing path command"),
            };
            *remaining = remaining.checked_sub(1).ok_or("too many visible marks")?;
            segments.push(segment);
        }
        if !visible {
            return Err("empty drawing path");
        }
        Ok(Self {
            width,
            ink,
            fill,
            dash,
            segments,
        })
    }
}

// Decimal inputs can put a point exactly on the edge even when the
// binary subtraction (e.g. 1.2 - 0.1) differs by one rounding step.
fn inside(value: f64, radius: f64, length: f64) -> bool {
    let eps = 16. * f64::EPSILON * length;
    radius - eps <= value && value <= length - radius + eps
}

// A cubic stays inside its control hull. If the hull extends beyond
// the drawing, only the derivative's interior roots can add extrema.
fn fits(points: [f64; 4], radius: f64, length: f64) -> bool {
    let [p, q, r, s] = points;
    if inside(q, radius, length) && inside(r, radius, length) {
        return true;
    }
    let at = |t: f64| {
        if !(0. ..=1.).contains(&t) {
            return true;
        }
        let u = 1. - t;
        let v = u * u * u * p + 3. * u * u * t * q + 3. * u * t * t * r + t * t * t * s;
        inside(v, radius, length)
    };
    let a = s - 3. * r + 3. * q - p;
    let b = r - 2. * q + p;
    let c = q - p;
    if a == 0. {
        return b == 0. || at(-c / (2. * b));
    }
    let d = b * b - a * c;
    if d < 0. {
        return true;
    }
    let numerator = -b - d.sqrt().copysign(b);
    at(numerator / a) && (numerator == 0. || at(c / numerator))
}

// Both SVG and Path2D accept the same canonical checked geometry.
impl fmt::Display for Path {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let point = |[x, y]: [f64; 2]| [SvgNumber(x), SvgNumber(y)];
        for &step in &self.segments {
            match step {
                Segment::Move(p) | Segment::Line(p) => {
                    let command = if matches!(step, Segment::Move(_)) {
                        'M'
                    } else {
                        'L'
                    };
                    let [x, y] = point(p);
                    write!(out, "{command}{x} {y}")?;
                }
                Segment::Cubic(a, b, end) => {
                    let [[a, b], [c, d], [x, y]] = [a, b, end].map(point);
                    write!(out, "C{a} {b} {c} {d} {x} {y}")?;
                }
                Segment::Close => out.write_str("Z")?,
            }
        }
        Ok(())
    }
}
