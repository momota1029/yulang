//! A TeX horizontal brace has four fixed curves and two rules.
//! Its ink extends past the rule on both sides. The protrusions do
//! not contribute to the height of the operator or its limits.
use super::super::panels::drawing::{Ink, Path, Segment};

#[derive(Clone, Copy)]
pub struct Brace {
    pub width: i32,
    design: u8,
    above: bool,
}

impl Brace {
    pub(super) fn new(size: u16, width: i32, design: i32, side: i32) -> Result<Self, &'static str> {
        if !(0..4).contains(&design)
            || !(0..=1).contains(&side)
            || width < (i32::from(size) * if design == 0 { 1927 } else { 1800 } + 500) / 1000
        {
            return Err("invalid horizontal brace");
        }
        Ok(Self {
            width,
            design: design as u8,
            above: side == 1,
        })
    }

    pub fn symbol(self) -> char {
        if self.above { '⏞' } else { '⏟' }
    }

    pub fn path(self, size: u16, ink: Ink) -> Path {
        use Segment::*;
        let em = f64::from(size) / 1000.;
        let width = f64::from(self.width);
        // CMEX7..10. Measure from the centre of the rule. A pointed
        // end is about one fifth of a rule thick on each side of its axis.
        let half = [73., 67.5, 63.5, 60.][usize::from(self.design)] * em;
        let reach = half + [231., 224., 218., 214.][usize::from(self.design)] * em;
        let cap = 0.4 * half;
        let tip = (if self.design == 0 { 481.75 } else { 450. } * em).min(width / 4.);
        let mut segments = Vec::with_capacity(20);
        // Draw two reflected halves. Each repeats the same tapered tip
        // after a half-turn. Extending the brace only lengthens the rules.
        for right in [false, true] {
            let point = |x: f64, y: f64| {
                [
                    if right { width - x } else { x },
                    if self.above { y } else { -y },
                ]
            };
            let end = reach - 1.75 * cap;
            segments.push(Move(point(-cap, end)));
            for middle in [false, true] {
                let p = |x: f64, y: f64| {
                    if middle {
                        point(width / 2. - x, -y)
                    } else {
                        point(x, y)
                    }
                };
                let q = |x: f64, y: f64| p(width / 2. - x, -y);
                segments.push(Cubic(
                    p(tip / 4., -0.2 * half),
                    p(0.75 * tip, -half),
                    p(tip, -half),
                ));
                segments.push(Line(q(tip, half)));
                segments.push(Cubic(
                    q(0.54 * tip, 1.06 * half),
                    q(0.24 * tip, 0.49 * reach),
                    q(cap, reach - 0.3 * cap),
                ));
                // The reflected half winds in the opposite direction.
                // Meet exactly on the axis so the two fills never cancel.
                if middle {
                    segments.push(Cubic(
                        q(0.8 * cap, reach + 0.1 * cap),
                        q(-cap, reach + 0.1 * cap),
                        q(-cap, end),
                    ));
                } else {
                    segments.push(Cubic(
                        q(0.8 * cap, reach),
                        q(0.3 * cap, reach),
                        q(0., reach),
                    ));
                    segments.push(Line(q(0., reach - 3.75 * cap)));
                }
            }
            segments.push(Close);
        }
        Path {
            width: 0.,
            ink,
            fill: Some(ink),
            dash: None,
            segments,
        }
    }
}
