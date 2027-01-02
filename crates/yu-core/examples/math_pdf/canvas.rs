//! Emit positioned glyph IDs, strokes and rules. Canvas receives the actual
//! OpenType outlines, including math variants with no Unicode spelling.
use super::outline::Path;
use super::{
    measure::Table,
    print::{Faces, Pages},
    scene::{Cluster, Mark, Scene},
    texts::Texts,
};
use krilla::{
    geom::{Point, Rect},
    text::KrillaGlyph,
};
use rustybuzz::ttf_parser::{Face, GlyphId, OutlineBuilder};
use serde::Serialize;
use yu_core::typeset::pdf::{
    Error, Settings,
    mixed::{BookTarget, Page},
};

#[derive(PartialEq, Serialize)]
#[serde(untagged)]
pub enum Item {
    Turn(i8, f32, f32, f32),
    Glyph(u32, f32, f32, f32, u32),
    Stroke(i8, f32, f32, f32, f32, f32, u32),
    Rule(i8, f32, f32, f32, f32, u32),
    Path(Box<Vector>),
    Image(Box<Raster>),
}

/// Tag, rectangle in slide points and sibling filename.
#[derive(PartialEq, Serialize)]
pub struct Raster(
    i8,
    f32,
    f32,
    f32,
    f32,
    String,
    #[serde(skip_serializing_if = "Option::is_none")] Option<([f32; 4], bool)>,
);

// Keep the large, uncommon path record out of every glyph's allocation.
// The fourth operand is the conversion from local drawing units to points.
#[derive(PartialEq, Serialize)]
/// Tag, origin, scale, SVG path, stroke width, dash, gap, fill and stroke.
pub struct Vector(
    pub i8,
    pub f32,
    pub f32,
    pub f32,
    pub String,
    pub f64,
    pub f64,
    pub f64,
    pub Option<u32>,
    pub u32,
);

pub struct Sheets<'a> {
    scene: &'a Scene,
    table: &'a Table,
    texts: &'a Texts,
    pages: Vec<Vec<Item>>,
    print: &'a mut Pages,
    items: Vec<Item>,
}

impl<'a> Sheets<'a> {
    pub fn new(scene: &'a Scene, table: &'a Table, texts: &'a Texts, print: &'a mut Pages) -> Self {
        Self {
            scene,
            table,
            texts,
            pages: vec![],
            print,
            items: vec![],
        }
    }

    fn vector_path(
        &mut self,
        at: Point,
        path: &yu_core::typeset::pdf::mixed::DiagramPath,
    ) -> Result<(), Error> {
        let [dash, gap] = path.dash.unwrap_or_default();
        self.items.push(Item::Path(Box::new(Vector(
            -3,
            at.x,
            at.y,
            1.,
            path.svg(),
            f64::from(path.width),
            f64::from(dash),
            f64::from(gap),
            path.fill.map(color),
            color(path.ink),
        ))));
        Ok(())
    }
}

impl BookTarget for Sheets<'_> {
    type Output = Vec<Vec<Item>>;
    fn slide_pages(&mut self, pages: &[std::ops::Range<usize>]) {
        self.print.slide_pages = pages.to_vec();
    }
    fn bookmarks(&mut self, outline: krilla::outline::Outline) {
        self.print.outline = Some(outline);
    }
    fn page(
        &mut self,
        _: usize,
        settings: &Settings,
        paint: impl FnOnce(&mut dyn Page) -> Result<(), Error>,
    ) -> Result<(), Error> {
        self.print.begin(settings);
        paint(self)?;
        self.pages.push(std::mem::take(&mut self.items));
        Ok(())
    }
    fn finish(self) -> Result<Self::Output, Error> {
        Ok(self.pages)
    }
}

fn color([r, g, b]: [u8; 3]) -> u32 {
    u32::from_be_bytes([0, r, g, b])
}
fn key(face: usize, id: u32) -> u32 {
    (face as u32) << 16 | id
}

// Canvas key 2 has always meant the single math font. Leave that key
// stable and shift only the new body slots across it.
const MATH: usize = 2;
// Outside the body slots but still positive in clients using a signed key.
const SCRIPT: usize = 0x7fff;
fn body_face(slot: usize) -> usize {
    if slot < MATH { slot } else { slot + 1 }
}

// A view transports a dictionary of outlines keyed by a signed integer.
// Keep the existing record and all ordinary keys, and cache a separate
// outline for each expansion actually requested. Reserve 0x7fff for math.
fn scaled_face(face: usize, amount: i8) -> usize {
    if amount == 0 || face >= 256 || !(-20..=20).contains(&amount) {
        face
    } else {
        face | ((usize::from((amount + 20) as u8) + 0x40) << 8)
    }
}

fn split_face(face: usize) -> (usize, i8) {
    if (0x4000..0x6900).contains(&face) {
        (face & 255, (face >> 8) as i8 - 0x54)
    } else {
        (face, 0)
    }
}

fn glyphs(dst: &mut Vec<Item>, at: Point, run: &[KrillaGlyph], face: usize, size: f32, ink: u32) {
    expanded_glyphs(dst, at, run, face, size, ink, 0)
}

fn expanded_glyphs(
    dst: &mut Vec<Item>,
    at: Point,
    run: &[KrillaGlyph],
    face: usize,
    size: f32,
    ink: u32,
    amount: i8,
) {
    let face = scaled_face(body_face(face), amount);
    let scale = 1. + f32::from(amount) / 1000.;
    let mut pen = at.x;
    for g in run {
        dst.push(Item::Glyph(
            key(face, g.glyph_id.to_u32()),
            pen + g.x_offset * size * scale,
            at.y - g.y_offset * size,
            size,
            ink,
        ));
        pen += g.x_advance * size;
    }
}

impl Page for Sheets<'_> {
    fn display_size(&mut self, paragraph: usize, size: f32) {
        self.print.display_sizes.insert(paragraph, size);
    }
    fn slide_line(&mut self, paragraph: usize, line: yu_core::typeset::pdf::mixed::SlideLine) {
        self.print
            .slide_lines
            .entry(paragraph)
            .or_default()
            .push(line);
    }
    fn rotate_row(&mut self, at: Point, angle: f32) {
        self.print.rotate_row(at, angle);
        self.items.push(Item::Turn(-5, at.x, at.y, angle));
    }
    fn slide_ball(&mut self, ball: yu_core::typeset::pdf::mixed::SlideBall) -> Result<(), Error> {
        self.print.slide_ball(ball)?;
        ball.paths(|at, path| self.vector_path(at, path))
    }
    fn diagram_path(
        &mut self,
        at: Point,
        path: &yu_core::typeset::pdf::mixed::DiagramPath,
    ) -> Result<(), Error> {
        self.print.diagram_path(at, path)?;
        self.vector_path(at, path)
    }
    fn web_link(&mut self, rect: Rect, uri: &str) {
        self.print.web_link(rect, uri);
    }
    fn link(&mut self, rect: Rect, page: usize, point: Point) {
        self.print.link(rect, page, point);
    }
    fn internal_link(
        &mut self,
        rect: Rect,
        page: usize,
        point: Point,
        source: usize,
        glyph: Option<(usize, usize)>,
        target: usize,
    ) {
        self.print
            .internal_link(rect, page, point, source, glyph, target);
    }
    fn text(
        &mut self,
        at: Point,
        items: &[KrillaGlyph],
        face: usize,
        text: &str,
        size: f32,
        ink: [u8; 3],
    ) {
        self.print.text(at, items, face, text, size, ink);
        glyphs(&mut self.items, at, items, face, size, color(ink));
    }
    fn expanded_text(
        &mut self,
        at: Point,
        items: &[KrillaGlyph],
        face: usize,
        text: &str,
        size: f32,
        ink: [u8; 3],
        expansion: i8,
    ) {
        self.print
            .expanded_text(at, items, face, text, size, ink, expansion);
        expanded_glyphs(
            &mut self.items,
            at,
            items,
            face,
            size,
            color(ink),
            expansion,
        );
    }
    fn rule(&mut self, x: f32, y: f32, w: f32, h: f32, ink: [u8; 3]) -> Result<(), Error> {
        self.print.rule(x, y, w, h, ink)?;
        self.items.push(Item::Rule(-2, x, y, w, h, color(ink)));
        Ok(())
    }
    fn object(&mut self, id: usize, x: f32, y: f32, size: f32, ink: [u8; 3]) {
        self.expanded_object(id, x, y, size, ink, 0);
    }
    fn expanded_object(
        &mut self,
        id: usize,
        x: f32,
        y: f32,
        size: f32,
        ink: [u8; 3],
        expansion: i8,
    ) {
        self.print.expanded_object(id, x, y, size, ink, expansion);
        let s = size / 1000.;
        let ink = color(ink);
        self.scene.visit_placed(id, [x, y], s, |x, y, mark, tint| {
            let ink = tint.map(color).unwrap_or(ink);
            match mark {
                Mark::Rectangle([x, y, w, h], c) => {
                    self.items.push(Item::Rule(-2, x, y, w, h, color(c)))
                }
                Mark::Image(img) => {
                    let (ox, oy) = img.origin(x, y);
                    let [x, y, w, h] = img
                        .viewport
                        .map_or([ox, oy, img.width, img.height], |v| v.rect);
                    self.items.push(Item::Image(Box::new(Raster(
                        -4,
                        x,
                        y,
                        w,
                        h,
                        img.name.clone(),
                        img.viewport.map(|v| (v.trim, v.bottom)),
                    ))));
                }
                Mark::Path(path) => {
                    let [dash, gap] = path.dash.unwrap_or_default();
                    self.items.push(Item::Path(Box::new(Vector(
                        -3,
                        x,
                        y,
                        s,
                        path.to_string(),
                        path.width,
                        dash,
                        gap,
                        path.fill.map(color),
                        color(path.ink),
                    ))));
                }
                Mark::Label(label) => {
                    if label.turn != 0. {
                        self.items
                            .push(Item::Turn(-5, x, y, label.turn.to_radians() as f32));
                    }
                    glyphs(
                        &mut self.items,
                        Point::from_xy(x, y),
                        &label.run.glyphs,
                        label.face,
                        (label.size * f64::from(s)) as f32,
                        color(label.color),
                    );
                    if label.turn != 0. {
                        self.items.push(Item::Turn(-5, 0., 0., 0.));
                    }
                }
                Mark::Text(i, n) => {
                    let (face, _, run) = &self.texts.runs[i];
                    glyphs(
                        &mut self.items,
                        Point::from_xy(x, y),
                        &run.glyphs,
                        *face,
                        n as f32 * s,
                        ink,
                    );
                }
                Mark::Glyph(_, _, n, Cluster::Stack(stack)) => {
                    let face = scaled_face(body_face(stack.face), expansion);
                    let em = f32::from(n) * s;
                    let top = y - stack.up as f32 * s;
                    for (id, offset) in stack.pieces() {
                        self.items.push(Item::Glyph(
                            key(face, id.into()),
                            x,
                            top + offset * em,
                            em,
                            ink,
                        ));
                    }
                }
                Mark::Glyph(_, _, size, Cluster::Brace(b)) => {
                    let path = b.path(size, [0; 3]);
                    self.items.push(Item::Path(Box::new(Vector(
                        -3,
                        x,
                        y,
                        s,
                        path.to_string(),
                        0.,
                        0.,
                        0.,
                        Some(ink),
                        ink,
                    ))));
                }
                Mark::Glyph(_, _, _, cluster @ Cluster::Bars { height, weight, .. }) => {
                    let h = height as f32 * s;
                    for x in cluster.positions(x, s) {
                        self.items.push(Item::Stroke(
                            -1,
                            x,
                            y - h / 2.,
                            0.,
                            h,
                            f32::from(weight) * s,
                            ink,
                        ));
                    }
                }
                Mark::Glyph(f, i, n, cluster) => {
                    let (cluster, optical, [x, y]) =
                        cluster.resolve(self.scene.optical.as_ref(), f, i, n, s, [x, y]);
                    let glyph = if let Some((face, id)) = optical {
                        key(scaled_face(body_face(face), expansion), id.into())
                    } else {
                        key(
                            if self.table.script_at(i).is_some() {
                                SCRIPT
                            } else {
                                scaled_face(MATH + f, expansion)
                            },
                            self.table.glyphs[i].id.into(),
                        )
                    };
                    for x in cluster.positions(x, s) {
                        self.items.push(Item::Glyph(glyph, x, y, n as f32 * s, ink));
                    }
                }
                Mark::Stroke(dx, dy, w) => self.items.push(Item::Stroke(
                    -1,
                    x,
                    y,
                    dx as f32 * s,
                    dy as f32 * s,
                    w as f32 * s,
                    ink,
                )),
            }
        })
    }
}

/// A horizontal scale in thousandths, applied once per cached outline.
struct Expanded<'a>(&'a mut Path, i8);
impl Expanded<'_> {
    fn x(&self, x: f32) -> f32 {
        x * (1000. + f32::from(self.1)) / 1000.
    }
}
impl OutlineBuilder for Expanded<'_> {
    fn move_to(&mut self, x: f32, y: f32) {
        self.0.move_to(self.x(x), y);
    }
    fn line_to(&mut self, x: f32, y: f32) {
        self.0.line_to(self.x(x), y);
    }
    fn quad_to(&mut self, a: f32, b: f32, x: f32, y: f32) {
        self.0.quad_to(self.x(a), b, self.x(x), y);
    }
    fn curve_to(&mut self, a: f32, b: f32, c: f32, d: f32, x: f32, y: f32) {
        self.0.curve_to(self.x(a), b, self.x(c), d, self.x(x), y);
    }
    fn close(&mut self) {
        self.0.close();
    }
}

// Paths are in font units. Include the vertical extent for partial redraws.
pub fn outline(fonts: &Faces, table: &Table, key: u32) -> Result<String, String> {
    let (face, amount) = split_face((key >> 16) as usize);
    let bytes = match face {
        MATH => &fonts.math,
        SCRIPT => {
            &table
                .script
                .as_ref()
                .ok_or("missing math script font")?
                .data
        }
        _ => fonts
            .bodies
            .get(if face < MATH { face } else { face - 1 })
            .ok_or("unknown face")?,
    };
    let face = Face::parse(bytes.as_ref(), 0).map_err(|e| e.to_string())?;
    let mut path = Path(String::new());
    let id = GlyphId(key as u16);
    let bounds = if amount == 0 {
        face.outline_glyph(id, &mut path)
    } else {
        face.outline_glyph(id, &mut Expanded(&mut path, amount))
    };
    // Pad integer bounds by one font unit on each side. A missing
    // bounding box on a nonempty outline disables clipping that glyph.
    let radius = match bounds {
        Some(r) => u32::from(r.y_min.unsigned_abs().max(r.y_max.unsigned_abs())) + 1,
        None if path.0.is_empty() => 0,
        None => u32::MAX,
    };
    Ok(format!("{},{} {}", face.units_per_em(), radius, path.0))
}

#[cfg(test)]
mod tests {
    #[test]
    fn expansion_keeps_canvas_keys_positive_and_separate_from_math() {
        for face in [0, 1, 3, 29, 255] {
            for amount in -20..=20 {
                let id = super::scaled_face(face, amount);
                assert_eq!(super::split_face(id), (face, amount));
                assert!(id < super::SCRIPT && id != super::MATH);
            }
        }
        assert_eq!(super::split_face(super::SCRIPT), (super::SCRIPT, 0));
        assert_eq!(super::split_face(super::MATH), (super::MATH, 0));
    }

    #[test]
    fn roman_body_keys_skip_the_math_font() {
        assert_eq!(
            [0, 1, 2, 3, 4, 5, 6].map(super::body_face),
            [0, 1, 3, 4, 5, 6, 7]
        );
    }
}
