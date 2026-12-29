use krilla::{Data, geom::Point, text::KrillaGlyph};
use rustybuzz::ttf_parser::{Face, name_id};
use std::fmt::Write;
use yu_core::typeset::pdf::Error;

pub(super) type Ink = [u8; 3];

// Keep coordinates in point units through all transformations. Round only
// once, when converting the positioned shape into English Metric Units.
pub(super) fn emu(points: impl Into<f64>) -> i64 {
    (points.into() * 12700.).round() as i64
}

pub(super) struct BodyFont {
    family: String,
    up: f32,
    down: f32,
    bold: bool,
    italic: bool,
}

impl BodyFont {
    pub(super) fn read(data: &Data) -> Result<Self, Error> {
        let face = Face::parse(data.as_ref(), 0).map_err(|_| Error::Font)?;
        let em = f32::from(face.units_per_em());
        let family = face
            .names()
            .into_iter()
            .filter(|name| name.name_id == name_id::FAMILY)
            .filter_map(|name| Some((name.language_id != 0x409, name.to_string()?)))
            .min_by_key(|(other, _)| *other)
            .map(|(_, name)| name)
            .ok_or(Error::Font)?;
        Ok(Self {
            family: xml(&family)?,
            up: f32::from(face.ascender()) / em,
            down: -f32::from(face.descender()) / em,
            bold: face.is_bold(),
            italic: face.is_italic(),
        })
    }
}

fn xml(value: &str) -> Result<String, Error> {
    let mut s = String::with_capacity(value.len());
    for ch in value.chars() {
        match ch {
            '&' => s.push_str("&amp;"),
            '<' => s.push_str("&lt;"),
            '>' => s.push_str("&gt;"),
            '"' => s.push_str("&quot;"),
            '\t' | '\n' | '\r' => s.push(ch),
            '\0'..='\u{1f}' | '\u{fffe}' | '\u{ffff}' => {
                return Err(Error::Furniture("PPTX: invalid XML character".into()));
            }
            _ => s.push(ch),
        }
    }
    Ok(s)
}

#[derive(Clone, Copy)]
pub(super) struct Bounds {
    pub x: i64,
    pub y: i64,
    pub w: i64,
    pub h: i64,
}

impl Bounds {
    pub(super) fn new(x: i64, y: i64, width: i64, height: i64) -> Self {
        Self {
            x,
            y,
            w: width.max(1),
            h: height.max(1),
        }
    }

    fn union(self, other: Self) -> Self {
        let x = self.x.min(other.x);
        let y = self.y.min(other.y);
        Self::new(
            x,
            y,
            (self.x + self.w).max(other.x + other.w) - x,
            (self.y + self.h).max(other.y + other.h) - y,
        )
    }

    fn transform(self, s: &mut String, group: bool, turn: f64) {
        let Self { x, y, w, h } = self;
        s.push_str("<a:xfrm");
        if turn != 0. {
            write!(s, " rot=\"{}\"", (turn * 60000.).round() as i32).unwrap();
        }
        write!(s, r#"><a:off x="{x}" y="{y}"/><a:ext cx="{w}" cy="{h}"/>"#).unwrap();
        if group {
            write!(
                s,
                r#"<a:chOff x="{x}" y="{y}"/><a:chExt cx="{w}" cy="{h}"/>"#
            )
            .unwrap();
        }
        s.push_str("</a:xfrm>");
    }
}

pub(super) fn fill(s: &mut String, ink: Ink) {
    let [r, g, b] = ink;
    write!(
        s,
        r#"<a:solidFill><a:srgbClr val="{r:02X}{g:02X}{b:02X}"/></a:solidFill>"#
    )
    .unwrap();
}

#[derive(Default)]
pub(super) struct Shapes {
    xml: String,
    count: usize,
    bounds: Option<Bounds>,
}

impl Shapes {
    pub(super) fn finish(self) -> String {
        self.xml
    }

    pub(super) fn child(&self) -> Self {
        Self {
            count: self.count,
            ..Self::default()
        }
    }

    fn reserve(&mut self, area: Bounds) -> usize {
        self.count += 1;
        self.bounds = Some(self.bounds.map_or(area, |b| b.union(area)));
        self.count + 1 // the root shape tree has id 1
    }

    pub(super) fn group(&mut self, child: Self) {
        let Some(bounds) = child.bounds else { return };
        let multiple = child.count > self.count + 1;
        self.count = child.count;
        if multiple {
            let id = self.reserve(bounds);
            write!(self.xml, r#"<p:grpSp><p:nvGrpSpPr><p:cNvPr id="{id}" name="Object {id}"/><p:cNvGrpSpPr/><p:nvPr/></p:nvGrpSpPr><p:grpSpPr>"#).unwrap();
            bounds.transform(&mut self.xml, true, 0.);
            self.xml.push_str("</p:grpSpPr>");
        } else {
            self.bounds = Some(self.bounds.map_or(bounds, |b| b.union(bounds)));
        }
        self.xml.push_str(&child.xml);
        if multiple {
            self.xml.push_str("</p:grpSp>");
        }
    }

    pub(super) fn shape(&mut self, name: &str, area: Bounds, text: bool) -> &mut String {
        self.placed_shape(name, area, area, text, 0.)
    }

    fn placed_shape(
        &mut self,
        name: &str,
        area: Bounds,
        visible: Bounds,
        text: bool,
        turn: f64,
    ) -> &mut String {
        let id = self.reserve(visible);
        let attr = if text { r#" txBox="1""# } else { "" };
        write!(self.xml, r#"<p:sp><p:nvSpPr><p:cNvPr id="{id}" name="{name} {id}"/><p:cNvSpPr{attr}/><p:nvPr/></p:nvSpPr><p:spPr>"#).unwrap();
        area.transform(&mut self.xml, false, turn);
        &mut self.xml
    }

    pub(super) fn picture(&mut self, [x, y, w, h]: [f64; 4], relationship: usize, trim: [f32; 4]) {
        let [l, t, r, b] = trim.map(|v| (v * 100000.).round() as i32);
        let crop = if trim == [0.; 4] {
            String::new()
        } else {
            format!(r#"<a:srcRect l="{l}" t="{t}" r="{r}" b="{b}"/>"#)
        };
        let area = Bounds::new(emu(x), emu(y), emu(w), emu(h));
        let id = self.reserve(area);
        write!(self.xml, r#"<p:pic><p:nvPicPr><p:cNvPr id="{id}" name="Image {id}"/><p:cNvPicPr><a:picLocks noChangeAspect="1"/></p:cNvPicPr><p:nvPr/></p:nvPicPr><p:blipFill><a:blip r:embed="rId{relationship}"/>{crop}<a:stretch><a:fillRect/></a:stretch></p:blipFill><p:spPr>"#).unwrap();
        area.transform(&mut self.xml, false, 0.);
        self.xml
            .push_str(r#"<a:prstGeom prst="rect"><a:avLst/></a:prstGeom></p:spPr></p:pic>"#);
    }

    pub(super) fn rectangle(&mut self, x: f32, y: f32, w: f32, h: f32, ink: Ink) {
        let s = self.shape("Rule", Bounds::new(emu(x), emu(y), emu(w), emu(h)), false);
        s.push_str(r#"<a:prstGeom prst="rect"><a:avLst/></a:prstGeom>"#);
        fill(s, ink);
        s.push_str("</p:spPr></p:sp>");
    }

    pub(super) fn text(
        &mut self,
        at: Point,
        turn: f64,
        items: &[KrillaGlyph],
        font: &BodyFont,
        source: &str,
        size: f32,
        ink: Ink,
    ) -> Result<(), Error> {
        // The source may be the full paragraph. Multiple glyphs of a single
        // shaping cluster share its byte range, which is emitted only once.
        let mut text = String::new();
        let mut previous = None;
        let mut width = 0.;
        for glyph in items {
            if previous != Some(&glyph.text_range) {
                text.push_str(&source[glyph.text_range.clone()]);
                previous = Some(&glyph.text_range);
            }
            width += glyph.x_advance;
        }
        if text.is_empty() {
            return Ok(());
        }
        let text = xml(&text)?;
        let bounds = Bounds::new(
            emu(at.x),
            emu(at.y - font.up * size),
            emu(width * size),
            emu((font.up + font.down) * size),
        );
        let s = if turn == 0. {
            self.shape("Text", bounds, true)
        } else {
            // DrawingML turns the shape about its centre. Place that
            // centre relative to the already rotated baseline origin.
            let (sin, cos) = turn.to_radians().sin_cos();
            let dx = f64::from(width * size) * 0.5;
            let dy = f64::from((font.down - font.up) * size) * 0.5;
            let cx = f64::from(at.x) + cos * dx - sin * dy;
            let cy = f64::from(at.y) + sin * dx + cos * dy;
            let half = f64::from((font.up + font.down) * size) * 0.5;
            let rect = |w, h| Bounds::new(emu(cx - w), emu(cy - h), emu(2. * w), emu(2. * h));
            let visible = rect(
                dx * cos.abs() + half * sin.abs(),
                dx * sin.abs() + half * cos.abs(),
            );
            self.placed_shape("Text", rect(dx, half), visible, true, turn)
        };
        s.push_str(concat!(
            r#"<a:prstGeom prst="rect"><a:avLst/></a:prstGeom><a:noFill/></p:spPr>"#,
            r#"<p:txBody><a:bodyPr wrap="none" lIns="0" tIns="0" rIns="0" bIns="0" anchor="ctr"><a:noAutofit/></a:bodyPr><a:lstStyle/>"#,
            r#"<a:p><a:pPr algn="l" marL="0" indent="0"><a:spcBef><a:spcPts val="0"/></a:spcBef><a:spcAft><a:spcPts val="0"/></a:spcAft><a:buNone/></a:pPr><a:r>"#
        ));
        let sz = (size * 100.).round().clamp(100., 400000.) as u32;
        let (b, i) = (u8::from(font.bold), u8::from(font.italic));
        write!(s, r#"<a:rPr sz="{sz}" b="{b}" i="{i}">"#).unwrap();
        fill(s, ink);
        let family = &font.family;
        write!(s, r#"<a:latin typeface="{family}"/><a:ea typeface="{family}"/></a:rPr><a:t>{text}</a:t></a:r></a:p></p:txBody></p:sp>"#).unwrap();
        Ok(())
    }
}

#[test]
fn editable_text_uses_the_visible_clusters_once_without_the_rest_of_the_paragraph() {
    use krilla::text::GlyphId;
    let glyph = |bytes| KrillaGlyph::new(GlyphId::new(1), 0.5, 0., 0., 0., bytes, None);
    let face = BodyFont {
        family: "Test".into(),
        up: 0.8,
        down: 0.2,
        bold: true,
        italic: false,
    };
    let mut slide = Shapes::default();
    let items = [glyph(1..4), glyph(1..4), glyph(4..5), glyph(5..6)];
    slide
        .text(
            Point::from_xy(2., 10.),
            0.,
            &items,
            &face,
            "x図&<y",
            10.,
            [0, 97, 112],
        )
        .unwrap();
    let contents = format!(
        r#"<root xmlns:p="presentation" xmlns:a="drawing">{}</root>"#,
        slide.finish()
    );
    let doc = roxmltree::Document::parse(&contents).unwrap();
    let text = doc.descendants().find(|n| n.has_tag_name("t")).unwrap();
    assert_eq!(text.text(), Some("図&<"));
    let offset = doc.descendants().find(|n| n.has_tag_name("off")).unwrap();
    assert_eq!(offset.attribute("x"), Some("25400"));
    assert_eq!(offset.attribute("y"), Some("25400"));
    assert!(doc.descendants().any(|n| n.attribute("txBox") == Some("1")));
    assert!(contents.contains("006170"));
    assert!(xml("bad\u{000c}").is_err());
}

#[test]
fn editable_text_turns_about_the_baseline_and_reserves_the_visible_bounds() {
    let face = BodyFont {
        family: "Test".into(),
        up: 0.8,
        down: 0.2,
        bold: false,
        italic: false,
    };
    let items = [KrillaGlyph::new(
        krilla::text::GlyphId::new(1),
        2.,
        0.,
        0.,
        0.,
        0..4,
        None,
    )];
    let mut slide = Shapes::default();
    slide
        .text(
            Point::from_xy(10., 30.),
            -90.,
            &items,
            &face,
            "Peak",
            10.,
            [0; 3],
        )
        .unwrap();
    // The text box is 20 by 10. Its centre moves from (20,27) to
    // (7,20). Grouping must use the rotated 10 by 20 footprint.
    let area = slide.bounds.unwrap();
    assert_eq!(
        [area.x, area.y, area.w, area.h],
        [2., 10., 10., 20.].map(emu)
    );
    let xml = slide.finish();
    assert!(xml.contains(r#"<a:xfrm rot="-5400000"><a:off x="-38100" y="190500"/>"#));
    assert!(xml.contains("<a:t>Peak</a:t>"));
}
