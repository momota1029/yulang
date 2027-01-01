//! Canvas items omit source text and link targets. Keep the original page
//! operations beside them until the worker drops the corresponding proof.
use super::{measure::Table, painter::Painter, scene::Scene, texts::Texts};
use krilla::{
    Data,
    geom::{Point, Rect},
    text::{Font, KrillaGlyph},
};
use std::{ops::Range, rc::Rc};
use yu_core::typeset::pdf::{
    Error, Settings,
    mixed::{self, BookTarget, Page},
};

#[derive(Clone)]
pub struct Faces {
    pub bodies: Vec<Data>,
    pub math: Data,
}

pub struct Edition {
    pub pages: Pages,
    pub texts: Rc<Texts>,
    pub scene: Scene,
    pub fonts: Faces,
    pub tables: Rc<[Table; 1]>,
}

#[cfg(not(target_arch = "wasm32"))]
pub mod selection;

type Ink = [u8; 3];
enum Draw {
    Turn(Point, f32),
    Ball(mixed::SlideBall),
    Path(Point, Box<mixed::DiagramPath>),
    Text(Point, Range<usize>, usize, Range<usize>, f32, Ink, i8),
    Rule(f32, f32, f32, f32, Ink),
    Object(usize, f32, f32, f32, Ink, i8),
    Link(Rect, usize, Point),
    Web(Rect, Box<str>),
}

#[derive(Default)]
pub struct Pages {
    pub outline: Option<krilla::outline::Outline>,
    pub slide_pages: Vec<Range<usize>>,
    pub display_sizes: std::collections::BTreeMap<usize, f32>,
    pub slide_lines: std::collections::BTreeMap<usize, Vec<mixed::SlideLine>>,
    starts: Vec<(Settings, usize)>,
    commands: Vec<Draw>,
    pub(super) references: Vec<Reference>,
    glyphs: Vec<KrillaGlyph>,
    source: String,
}

pub(super) struct Reference {
    pub page: usize,
    pub rect: Rect,
    pub source: usize,
    pub glyph: Option<(usize, usize)>,
    pub target: usize,
    pub destination: (usize, Point),
}

impl Pages {
    pub fn begin(&mut self, settings: &Settings) {
        self.starts.push((settings.clone(), self.commands.len()));
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn commands_on(&self, page: usize) -> &[Draw] {
        let start = self.starts[page].1;
        let stop = self
            .starts
            .get(page + 1)
            .map_or(self.commands.len(), |(_, n)| *n);
        &self.commands[start..stop]
    }

    // Use the same destinations as the PDF, including page references and
    // citations whose printed text need not match the author's source.
    #[cfg(not(target_arch = "wasm32"))]
    pub fn links(&self, first: usize, end: usize) -> Vec<serde_json::Value> {
        let mut links = vec![];
        for page in first..end {
            for command in self.commands_on(page) {
                if let Draw::Link(rect, to, point) = command {
                    links.push(serde_json::json!({
                        "page": page, "left": rect.left(), "top": rect.top(),
                        "right": rect.right(), "bottom": rect.bottom(),
                        "to": to, "x": point.x, "y": point.y,
                    }));
                }
            }
        }
        links
    }

    fn render(
        &self,
        mut target: impl BookTarget<Output = Vec<u8>>,
        fonts: &[Data],
    ) -> Result<Vec<u8>, Error> {
        target.prepare(fonts)?;
        if let Some(outline) = &self.outline {
            target.bookmarks(outline.clone());
        }
        for (i, (settings, start)) in self.starts.iter().enumerate() {
            let end = self.starts.get(i + 1).map_or(self.commands.len(), |p| p.1);
            target.page(i, settings, |page| {
                for draw in &self.commands[*start..end] {
                    match *draw {
                        Draw::Turn(at, angle) => page.rotate_row(at, angle),
                        Draw::Ball(ball) => page.slide_ball(ball)?,
                        Draw::Path(at, ref path) => page.diagram_path(at, path)?,
                        Draw::Text(at, ref glyphs, face, ref text, size, ink, expansion) => page
                            .expanded_text(
                                at,
                                &self.glyphs[glyphs.clone()],
                                face,
                                &self.source[text.clone()],
                                size,
                                ink,
                                expansion,
                            ),
                        Draw::Rule(x, y, w, h, ink) => page.rule(x, y, w, h, ink)?,
                        Draw::Object(id, x, y, size, ink, 0) => page.object(id, x, y, size, ink),
                        Draw::Object(id, x, y, size, ink, amount) => {
                            page.expanded_object(id, x, y, size, ink, amount)
                        }
                        Draw::Link(rect, to, point) => page.link(rect, to, point),
                        Draw::Web(rect, ref uri) => page.web_link(rect, uri),
                    }
                }
                Ok(())
            })?;
        }
        target.finish()
    }
}

impl Page for Pages {
    fn slide_ball(&mut self, ball: mixed::SlideBall) -> Result<(), Error> {
        self.commands.push(Draw::Ball(ball));
        Ok(())
    }
    fn rotate_row(&mut self, at: Point, angle: f32) {
        self.commands.push(Draw::Turn(at, angle));
    }
    fn diagram_path(&mut self, at: Point, path: &mixed::DiagramPath) -> Result<(), Error> {
        self.commands.push(Draw::Path(at, Box::new(path.clone())));
        Ok(())
    }
    fn text(
        &mut self,
        at: Point,
        items: &[KrillaGlyph],
        face: usize,
        text: &str,
        size: f32,
        ink: Ink,
    ) {
        self.expanded_text(at, items, face, text, size, ink, 0)
    }
    fn expanded_text(
        &mut self,
        at: Point,
        items: &[KrillaGlyph],
        face: usize,
        text: &str,
        size: f32,
        ink: Ink,
        expansion: i8,
    ) {
        let glyphs = self.glyphs.len();
        let bytes = self.source.len();
        self.glyphs.extend_from_slice(items);
        self.source.push_str(text);
        self.commands.push(Draw::Text(
            at,
            glyphs..self.glyphs.len(),
            face,
            bytes..self.source.len(),
            size,
            ink,
            expansion,
        ));
    }
    fn rule(&mut self, x: f32, y: f32, w: f32, h: f32, ink: Ink) -> Result<(), Error> {
        self.commands.push(Draw::Rule(x, y, w, h, ink));
        Ok(())
    }
    fn object(&mut self, id: usize, x: f32, y: f32, size: f32, ink: Ink) {
        self.expanded_object(id, x, y, size, ink, 0);
    }
    fn expanded_object(&mut self, id: usize, x: f32, y: f32, size: f32, ink: Ink, expansion: i8) {
        self.commands
            .push(Draw::Object(id, x, y, size, ink, expansion));
    }
    fn web_link(&mut self, rect: Rect, uri: &str) {
        self.commands.push(Draw::Web(rect, uri.into()));
    }
    fn link(&mut self, rect: Rect, page: usize, point: Point) {
        self.commands.push(Draw::Link(rect, page, point));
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
        self.references.push(Reference {
            page: self.starts.len() - 1,
            rect,
            source,
            glyph,
            target,
            destination: (page, point),
        });
        self.link(rect, page, point);
    }
}

impl Edition {
    pub fn pdf(&self) -> Result<Vec<u8>, String> {
        if let Some(image) = self.scene.images().next() {
            return Err(format!(
                "slide image {:?} requires image data for PDF export",
                image.name
            ));
        }
        self.render_pdf(
            #[cfg(not(target_family = "wasm"))]
            None,
        )
    }

    #[cfg(not(target_family = "wasm"))]
    pub fn pdf_with_images(
        &self,
        mut files: std::collections::HashMap<String, Vec<u8>>,
    ) -> Result<Vec<u8>, String> {
        let mut budget = super::raster::Budget::default();
        let mut images = std::collections::BTreeMap::new();
        for image in self.scene.images() {
            let name = &image.name;
            if images.contains_key(name) {
                continue;
            }
            let bytes = files
                .remove(name)
                .ok_or_else(|| format!("missing slide image {name:?}"))?;
            let raster = budget
                .decode(name, bytes)
                .and_then(|r| r.pdf())
                .map_err(|e| format!("slide image {name:?}: {e}"))?;
            images.insert(name.clone(), raster);
        }
        if !files.is_empty() {
            return Err("unexpected slide image".into());
        }
        self.render_pdf(Some(&images))
    }

    fn render_pdf(
        &self,
        #[cfg(not(target_family = "wasm"))] images: Option<
            &std::collections::BTreeMap<String, super::raster::Figure>,
        >,
    ) -> Result<Vec<u8>, String> {
        let math = Font::new(self.fonts.math.clone(), 0).ok_or("invalid math font")?;
        let bodies = self
            .fonts
            .bodies
            .iter()
            .map(|f| Font::new(f.clone(), 0).ok_or("invalid font"))
            .collect::<Result<Vec<_>, _>>()?;
        let painter = Painter {
            optical: self.scene.optical.as_ref(),
            #[cfg(not(target_family = "wasm"))]
            images,
            texts: &self.texts,
            bodies: &bodies,
            fonts: std::slice::from_ref(&math),
            tables: &self.tables[..],
        };
        let mut invalid = false;
        let target = mixed::pdf_target(|surface, id, x, y, size, ink| {
            let scale = size / 1000.;
            self.scene
                .visit_placed(id, [x, y], scale, |x, y, mark, tint| {
                    let ink = tint.unwrap_or(ink);
                    invalid |= !painter.draw(surface, x, y, scale, mark, ink);
                });
        });
        let bytes = self
            .pages
            .render(target, &self.fonts.bodies)
            .map_err(|e| format!("PDF: {e:?}"))?;
        if invalid {
            return Err("invalid line segment".into());
        }
        Ok(bytes)
    }
}
