//! The bigsphere radial shading from beamerbaseauxtemplates.sty.
//! One unit is an ex in the normal face, including the PGF scale.
use super::{DiagramPath, Error, Point, Surface};
use krilla::{
    color::rgb,
    geom::{PathBuilder, Transform},
    num::NormalizedF32,
    paint::{Fill, RadialGradient, Stop},
};

const FOCUS: [f32; 2] = [-0.1849315, -0.2260273];
const RADIUS: f32 = 0.53;

#[derive(Clone, Copy)]
pub struct SlideBall {
    pub(in super::super) center: Point,
    pub(in super::super) unit: f32,
    pub(in super::super) gray: bool,
    pub(in super::super) digit: Option<f32>,
}

impl SlideBall {
    fn stops(self) -> [(f32, [u8; 3]); 5] {
        // xcolor blends of item projected.bg with white and black,
        // ending at the background of the outer box.
        let bg: [f32; 3] = if self.gray { [0.8; 3] } else { [0.2, 0.2, 0.7] };
        let mix = |a: f32, b: f32| bg.map(|v| ((a * v + b) * 255.).round() as u8);
        [
            (0., mix(0.15, 0.85)),
            (0.1643835, mix(0.75, 0.25)),
            (0.3287671, mix(0.7, 0.)),
            (0.4520547, mix(0.5, 0.)),
            (RADIUS, [255; 3]),
        ]
    }

    pub(super) fn paint(self, surface: &mut Surface<'_>) -> Result<(), Error> {
        let stops = self
            .stops()
            .into_iter()
            .map(|(r, [red, green, blue])| Stop {
                offset: NormalizedF32::new(r / RADIUS).unwrap(),
                color: rgb::Color::new(red, green, blue).into(),
                opacity: NormalizedF32::ONE,
            })
            .collect();
        let Point { x, y } = self.center;
        let r = RADIUS * self.unit;
        let gradient = RadialGradient {
            fx: x + FOCUS[0] * self.unit,
            fy: y + FOCUS[1] * self.unit,
            fr: 0.,
            cx: x,
            cy: y,
            cr: r,
            transform: Transform::identity(),
            spread_method: Default::default(),
            stops,
            anti_alias: true,
        };
        let mut circle = PathBuilder::new();
        let k = 0.5522848 * r;
        circle.move_to(x + r, y);
        circle.cubic_to(x + r, y + k, x + k, y + r, x, y + r);
        circle.cubic_to(x - k, y + r, x - r, y + k, x - r, y);
        circle.cubic_to(x - r, y - k, x - k, y - r, x, y - r);
        circle.cubic_to(x + k, y - r, x + r, y - k, x + r, y);
        circle.close();
        surface.set_stroke(None);
        surface.set_fill(Some(Fill {
            paint: gradient.into(),
            ..Fill::default()
        }));
        surface.draw_path(&circle.finish().ok_or(Error::Geometry)?);
        Ok(())
    }

    /// Portable vector approximation for consumers that only support
    /// solid fills. Preserve the offset focal point of the original.
    pub fn paths(
        self,
        mut draw: impl FnMut(Point, &DiagramPath) -> Result<(), Error>,
    ) -> Result<(), Error> {
        let stops = self.stops();
        for pair in stops.windows(2).rev() {
            let (inner, a) = pair[0];
            let (outer, b) = pair[1];
            for i in (0..4).rev() {
                let r = inner + (outer - inner) * ((i + 1) as f32 / 4.);
                let t = (i as f32 + 0.5) / 4.;
                let ink = std::array::from_fn(|j| {
                    ((1. - t) * f32::from(a[j]) + t * f32::from(b[j])).round() as u8
                });
                let shift = (1. - r / RADIUS) * self.unit;
                let center = Point::from_xy(
                    self.center.x + FOCUS[0] * shift,
                    self.center.y + FOCUS[1] * shift,
                );
                let points = (0..24)
                    .map(|j| {
                        let (s, c) = (std::f32::consts::TAU * j as f32 / 24.).sin_cos();
                        [c * r * self.unit, s * r * self.unit]
                    })
                    .collect();
                draw(
                    center,
                    &DiagramPath {
                        points,
                        closed: true,
                        width: 0.,
                        ink,
                        fill: Some(ink),
                        dash: None,
                    },
                )?;
            }
        }
        Ok(())
    }
}
