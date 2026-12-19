use super::{Fields, Ink};
use std::fmt;

pub struct Path {
    pub width: i32,
    pub ink: Ink,
    pub fill: Option<Ink>,
    pub dash: Option<[i32; 2]>,
    pub segments: Vec<Segment>,
}

#[derive(Clone, Copy)]
pub enum Segment {
    Move([i32; 2]),
    Line([i32; 2]),
    Cubic([i32; 2], [i32; 2], [i32; 2]),
    Close,
}

impl Path {
    pub(super) fn read(
        mut f: Fields<'_>,
        size: [i32; 2],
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
        if fill.is_none() && width == 0 {
            return Err("drawing path needs a stroke or fill");
        }
        let dash = match [f.number(true)?, f.number(true)?] {
            [0, 0] => None,
            [a, b] if a > 0 && b > 0 && width > 0 => Some([a, b]),
            _ => return Err("invalid drawing dash"),
        };
        let radius = f64::from(width) / 2.;
        let check = |p: [i32; 2]| {
            for (value, bound) in p.into_iter().zip(size) {
                if !(radius..=f64::from(bound) - radius).contains(&f64::from(value)) {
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

// A cubic stays inside its control hull. If the hull extends beyond
// the drawing, only the derivative's interior roots can add extrema.
fn fits(points: [i32; 4], radius: f64, length: i32) -> bool {
    let [p, q, r, s] = points.map(f64::from);
    let hi = f64::from(length) - radius;
    let inside = |x: f64| (radius..=hi).contains(&x);
    if inside(q) && inside(r) {
        return true;
    }
    let at = |t: f64| {
        if !(0. ..=1.).contains(&t) {
            return true;
        }
        let u = 1. - t;
        let v = u * u * u * p + 3. * u * u * t * q + 3. * u * t * t * r + t * t * t * s;
        let eps = 16. * f64::EPSILON * f64::from(length);
        radius - eps <= v && v <= hi + eps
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
        for step in &self.segments {
            match step {
                Segment::Move([x, y]) => write!(out, "M{x} {y}")?,
                Segment::Line([x, y]) => write!(out, "L{x} {y}")?,
                Segment::Cubic([a, b], [c, d], [x, y]) => write!(out, "C{a} {b} {c} {d} {x} {y}")?,
                Segment::Close => out.write_str("Z")?,
            }
        }
        Ok(())
    }
}
