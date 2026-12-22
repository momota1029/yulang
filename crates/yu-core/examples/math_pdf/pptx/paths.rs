//! Native freeform geometry. Retain Bézier control points and subpaths,
//! including the reverse-winding counters of mathematical glyphs.
use super::super::panels::drawing::{Path, Segment};
use super::shapes::{Bounds, Ink, Shapes, emu, fill};
use krilla::geom::Point;
use rustybuzz::ttf_parser::{Face, GlyphId, OutlineBuilder};
use std::fmt::Write;
use yu_core::typeset::pdf::Error;

type Pt = [i64; 2];

enum Step {
    Move(Pt),
    Line(Pt),
    Quadratic(Pt, Pt),
    Cubic(Pt, Pt, Pt),
    Close,
}

struct Geometry {
    origin: Point,
    scale: f64,
    min: Pt,
    max: Pt,
    steps: Vec<Step>,
}

impl Geometry {
    fn new(origin: Point, scale: f64) -> Self {
        Self {
            origin,
            scale,
            min: [i64::MAX; 2],
            max: [i64::MIN; 2],
            steps: Vec::new(),
        }
    }

    fn point(&mut self, [x, y]: [f64; 2]) -> Pt {
        let p = [
            emu(f64::from(self.origin.x) + x * self.scale),
            emu(f64::from(self.origin.y) + y * self.scale),
        ];
        for (i, v) in p.into_iter().enumerate() {
            self.min[i] = self.min[i].min(v);
            self.max[i] = self.max[i].max(v);
        }
        p
    }

    // OpenType outlines have a y-up coordinate system.
    fn glyph_point(&mut self, x: f32, y: f32) -> Pt {
        self.point([x.into(), (-y).into()])
    }

    fn path(self, shapes: &mut Shapes, fill_color: Option<Ink>, pen: Option<Pen>) {
        let [x, y] = self.min;
        let bounds = Bounds::new(x, y, self.max[0] - x, self.max[1] - y);
        let s = shapes.shape("Path", bounds, false);
        s.push_str(concat!(
            "<a:custGeom><a:avLst/><a:gdLst/><a:ahLst/><a:cxnLst/>",
            r#"<a:rect l="l" t="t" r="r" b="b"/><a:pathLst>"#
        ));
        let mode = if fill_color.is_none() { "none" } else { "norm" };
        let stroke = u8::from(pen.is_some());
        write!(
            s,
            r#"<a:path w="{}" h="{}" fill="{mode}" stroke="{stroke}">"#,
            bounds.w, bounds.h
        )
        .unwrap();
        let mut draw = |name: &str, points: &[Pt]| {
            write!(s, "<a:{name}>").unwrap();
            for &[px, py] in points {
                write!(s, r#"<a:pt x="{}" y="{}"/>"#, px - x, py - y).unwrap();
            }
            write!(s, "</a:{name}>").unwrap();
        };
        for step in self.steps {
            match step {
                Step::Move(a) => draw("moveTo", &[a]),
                Step::Line(a) => draw("lnTo", &[a]),
                Step::Quadratic(a, b) => draw("quadBezTo", &[a, b]),
                Step::Cubic(a, b, c) => draw("cubicBezTo", &[a, b, c]),
                Step::Close => draw("close", &[]),
            }
        }
        s.push_str("</a:path></a:pathLst></a:custGeom>");
        match fill_color {
            Some(rgb) => fill(s, rgb),
            None => s.push_str("<a:noFill/>"),
        }
        if let Some(Pen { width, ink, dash }) = pen {
            write!(
                s,
                r#"<a:ln w="{}" cap="flat">"#,
                emu(width * self.scale).max(1)
            )
            .unwrap();
            fill(s, ink);
            if let Some(dash) = dash {
                // DrawingML measures each part as thousandths of a percent
                // of the pen width, not a length in shape coordinates.
                let [d, sp] = dash.map(|v| (100000. * v / width).round().max(1.) as i32);
                write!(s, r#"<a:custDash><a:ds d="{d}" sp="{sp}"/></a:custDash>"#).unwrap();
            }
            s.push_str("<a:round/></a:ln>");
        } else {
            s.push_str("<a:ln><a:noFill/></a:ln>");
        }
        s.push_str("</p:spPr></p:sp>");
    }
}

struct Pen {
    width: f64,
    ink: Ink,
    dash: Option<[f64; 2]>,
}

impl OutlineBuilder for Geometry {
    fn move_to(&mut self, x: f32, y: f32) {
        let p = self.glyph_point(x, y);
        self.steps.push(Step::Move(p));
    }
    fn line_to(&mut self, x: f32, y: f32) {
        let p = self.glyph_point(x, y);
        self.steps.push(Step::Line(p));
    }
    fn quad_to(&mut self, a: f32, b: f32, x: f32, y: f32) {
        let step = Step::Quadratic(self.glyph_point(a, b), self.glyph_point(x, y));
        self.steps.push(step);
    }
    fn curve_to(&mut self, a: f32, b: f32, c: f32, d: f32, x: f32, y: f32) {
        let step = Step::Cubic(
            self.glyph_point(a, b),
            self.glyph_point(c, d),
            self.glyph_point(x, y),
        );
        self.steps.push(step);
    }
    fn close(&mut self) {
        self.steps.push(Step::Close);
    }
}

impl Shapes {
    // The graph fitter returns physical points relative to a shaped node.
    // Apply its origin once. Scene paths below instead use drawing units.
    pub(super) fn diagram(
        &mut self,
        at: Point,
        path: &yu_core::typeset::pdf::mixed::DiagramPath,
    ) -> Result<(), Error> {
        if path.points.len() < 2 {
            return Err(Error::Geometry);
        }
        let mut shape = Geometry::new(at, 1.);
        for (i, point) in path.points.iter().enumerate() {
            let p = shape.point(point.map(f64::from));
            shape
                .steps
                .push(if i == 0 { Step::Move(p) } else { Step::Line(p) });
        }
        if path.closed {
            shape.steps.push(Step::Close);
        }
        let pen = (path.width > 0.).then_some(Pen {
            width: path.width.into(),
            ink: path.ink,
            dash: path.dash.map(|dash| dash.map(f64::from)),
        });
        shape.path(self, path.fill, pen);
        Ok(())
    }

    pub(super) fn glyph(
        &mut self,
        at: Point,
        face: &Face<'_>,
        id: GlyphId,
        size: f32,
        ink: Ink,
    ) -> Result<(), Error> {
        let mut shape = Geometry::new(at, f64::from(size) / f64::from(face.units_per_em()));
        if face.outline_glyph(id, &mut shape).is_none() {
            return Err(Error::Font);
        }
        shape.path(self, Some(ink), None);
        Ok(())
    }

    pub(super) fn stroke(&mut self, at: Point, delta: [i32; 2], width: i32, scale: f32, ink: Ink) {
        let mut shape = Geometry::new(at, scale.into());
        let p = shape.point([0., 0.]);
        let q = shape.point(delta.map(f64::from));
        shape.steps.extend([Step::Move(p), Step::Line(q)]);
        shape.path(
            self,
            None,
            Some(Pen {
                width: width.into(),
                ink,
                dash: None,
            }),
        );
    }

    pub(super) fn path(&mut self, at: Point, path: &Path, scale: f32) {
        let mut shape = Geometry::new(at, scale.into());
        for &segment in &path.segments {
            let step = match segment {
                Segment::Move(p) => Step::Move(shape.point(p)),
                Segment::Line(p) => Step::Line(shape.point(p)),
                Segment::Cubic(a, b, c) => {
                    Step::Cubic(shape.point(a), shape.point(b), shape.point(c))
                }
                Segment::Close => Step::Close,
            };
            shape.steps.push(step);
        }
        let pen = (path.width > 0.).then_some(Pen {
            width: path.width,
            ink: path.ink,
            dash: path.dash,
        });
        shape.path(self, path.fill, pen);
    }
}

#[test]
fn shaped_diagram_keeps_origin_dash_fill_and_closed_path() {
    let mut shapes = Shapes::default();
    shapes
        .diagram(
            Point::from_xy(45., 20.),
            &yu_core::typeset::pdf::mixed::DiagramPath {
                points: vec![[-5., 3.], [15., 3.], [0., -10.]],
                closed: true,
                width: 0.5,
                ink: [0, 17, 0],
                fill: Some([34, 34, 34]),
                dash: Some([2., 1.]),
            },
        )
        .unwrap();
    let xml = shapes.finish();
    assert!(xml.contains(r#"<a:off x="508000" y="127000"/>"#));
    assert!(xml.contains(r#"<a:ext cx="254000" cy="165100"/>"#));
    assert!(xml.contains(r#"<a:ds d="400000" sp="200000"/>"#));
    assert!(xml.contains(r#"<a:ln w="6350""#));
    assert!(xml.contains(r#"<a:srgbClr val="222222""#) && xml.contains("<a:close>"));
}

#[test]
fn math_outlines_keep_the_baseline_and_invert_the_font_axis() {
    let mut curve = Geometry::new(Point::from_xy(20., 35.), 0.01);
    curve.move_to(0., 0.);
    curve.quad_to(100., 600., 500., -200.);
    curve.close();
    let mut shapes = Shapes::default();
    curve.path(&mut shapes, Some([20, 30, 40]), None);
    let content = format!(
        r#"<root xmlns:p="presentation" xmlns:a="drawing">{}</root>"#,
        shapes.finish()
    );
    let doc = roxmltree::Document::parse(&content).unwrap();
    let origin = doc.descendants().find(|n| n.has_tag_name("off")).unwrap();
    assert_eq!(origin.attribute("y"), Some("368300")); // 35 - 6 pt
    let points = doc
        .descendants()
        .filter(|n| n.has_tag_name("pt"))
        .map(|n| n.attribute("y").unwrap())
        .collect::<Vec<_>>();
    assert_eq!(points, ["76200", "0", "101600"]); // 6, 0, 8 pt inside shape
}
