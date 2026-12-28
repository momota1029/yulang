//! Emit positioned glyph IDs, strokes and rules. Canvas receives the actual
//! OpenType outlines, including math variants with no Unicode spelling.
use super::outline::Path;
use super::{
    measure::Table,
    print::{Faces, Pages},
    scene::{Mark, Scene},
    texts::Texts,
};
use krilla::{
    geom::{Point, Rect},
    text::KrillaGlyph,
};
use rustybuzz::ttf_parser::{Face, GlyphId};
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

fn glyphs(dst: &mut Vec<Item>, at: Point, run: &[KrillaGlyph], face: usize, size: f32, ink: u32) {
    let mut pen = at.x;
    for g in run {
        dst.push(Item::Glyph(
            key(body_face(face), g.glyph_id.to_u32()),
            pen + g.x_offset * size,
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
    fn diagram_path(
        &mut self,
        at: Point,
        path: &yu_core::typeset::pdf::mixed::DiagramPath,
    ) -> Result<(), Error> {
        self.print.diagram_path(at, path)?;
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
    fn web_link(&mut self, rect: Rect, uri: &str) {
        self.print.web_link(rect, uri);
    }
    fn link(&mut self, rect: Rect, page: usize, point: Point) {
        self.print.link(rect, page, point);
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
    fn rule(&mut self, x: f32, y: f32, w: f32, h: f32, ink: [u8; 3]) -> Result<(), Error> {
        self.print.rule(x, y, w, h, ink)?;
        self.items.push(Item::Rule(-2, x, y, w, h, color(ink)));
        Ok(())
    }
    fn object(&mut self, id: usize, x: f32, y: f32, size: f32, ink: [u8; 3]) {
        self.print.object(id, x, y, size, ink);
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
                    let [x, y, w, h] = img.viewport.map_or(
                        [ox.round(), oy.round(), img.width as f32, img.height as f32],
                        |v| v.rect,
                    );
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
                Mark::Glyph(f, i, n) => self.items.push(Item::Glyph(
                    key(
                        if self.table.script_at(i).is_some() {
                            SCRIPT
                        } else {
                            MATH + f
                        },
                        self.table.glyphs[i].id.into(),
                    ),
                    x,
                    y,
                    n as f32 * s,
                    ink,
                )),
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

// Paths are in font units. Include the vertical extent for partial redraws.
pub fn outline(fonts: &Faces, table: &Table, key: u32) -> Result<String, String> {
    let face = (key >> 16) as usize;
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
    let bounds = face.outline_glyph(GlyphId(key as u16), &mut path);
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
    fn roman_body_keys_skip_the_math_font() {
        assert_eq!(
            [0, 1, 2, 3, 4, 5, 6].map(super::body_face),
            [0, 1, 3, 4, 5, 6, 7]
        );
    }
}
