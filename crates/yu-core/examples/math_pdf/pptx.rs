//! PowerPoint output from the same final, positioned pages as the PDF.
//! Keep body runs and labels editable. A drawing or equation forms a group
//! of native DrawingML shapes, including outlines for mathematical variants.
use super::{
    flow::images::Images,
    measure::Table,
    painter::fit_image,
    scene::{Cluster, Mark, Scene},
    texts::Texts,
};
use krilla::{Data, geom::Point, text::KrillaGlyph};
use rustybuzz::ttf_parser::{Face, GlyphId};
use shapes::{BodyFont, Ink, Shapes, emu};
use yu_core::typeset::pdf::{
    Error, Settings,
    mixed::{BookTarget, Page},
};

mod figures;
mod package;
mod paths;
mod shapes;
#[cfg(test)]
mod tests;

pub(super) fn target<'a>(
    scene: &'a Scene,
    texts: &'a Texts,
    tables: &'a [Table],
    math: &'a [Data],
    images: Images,
) -> impl BookTarget<Output = Vec<u8>> + 'a {
    Presentation {
        scene,
        texts,
        tables,
        math: math
            .iter()
            .map(|d| Face::parse(d.as_ref(), 0).ok())
            .collect(),
        bodies: Vec::new(),
        size: None,
        slides: Vec::new(),
        images,
    }
}

struct Presentation<'a> {
    scene: &'a Scene,
    texts: &'a Texts,
    tables: &'a [Table],
    math: Option<Vec<Face<'a>>>,
    bodies: Vec<BodyFont>,
    size: Option<[i64; 2]>,
    slides: Vec<package::Page>,
    images: Images,
}

impl BookTarget for Presentation<'_> {
    type Output = Vec<u8>;

    fn prepare(&mut self, fonts: &[Data]) -> Result<(), Error> {
        if self.math.as_ref().map(Vec::len) != Some(self.tables.len()) {
            return Err(Error::Font);
        }
        self.bodies = fonts.iter().map(BodyFont::read).collect::<Result<_, _>>()?;
        figures::prepare(&mut self.images, fonts.first())?;
        Ok(())
    }

    fn page(
        &mut self,
        _: usize,
        settings: &Settings,
        paint: impl FnOnce(&mut dyn Page) -> Result<(), Error>,
    ) -> Result<(), Error> {
        let size = [emu(settings.width), emu(settings.height)];
        // A presentation has a single page size, between 1 and 56 inches.
        if size.iter().any(|v| !(914400..=51206400).contains(v))
            || self.size.is_some_and(|previous| previous != size)
        {
            return Err(Error::Geometry);
        }
        self.size = Some(size);
        let mut slide = Slide {
            deck: self,
            shapes: Shapes::default(),
            pictures: Vec::new(),
            error: None,
        };
        paint(&mut slide)?;
        if let Some(error) = slide.error {
            return Err(error);
        }
        let content = package::Page {
            xml: slide.shapes.finish(),
            pictures: slide.pictures,
        };
        self.slides.push(content);
        Ok(())
    }

    fn finish(self) -> Result<Vec<u8>, Error> {
        package::build(self.size.ok_or(Error::Empty)?, self.slides, self.images)
            .map_err(|e| Error::Furniture(format!("PPTX: {e}")))
    }
}

struct Slide<'a> {
    deck: &'a Presentation<'a>,
    shapes: Shapes,
    pictures: Vec<String>,
    // Page::text and Page::object cannot return errors. Reject the whole
    // page on failure rather than silently publishing a partial slide.
    error: Option<Error>,
}

impl Page for Slide<'_> {
    fn text(
        &mut self,
        at: Point,
        items: &[KrillaGlyph],
        face: usize,
        text: &str,
        size: f32,
        ink: Ink,
    ) {
        if text.is_empty()
            && let [mark] = items
        {
            // Separate shape, so the generated mark never changes the word.
            let mut mark = mark.clone();
            mark.text_range = 0..1;
            self.text(at, &[mark], face, "-", size, ink);
            return;
        }
        if self.error.is_none() {
            self.error = self
                .shapes
                .text(at, 0., items, &self.deck.bodies[face], text, size, ink)
                .err();
        }
    }

    fn rule(&mut self, x: f32, y: f32, width: f32, height: f32, ink: Ink) -> Result<(), Error> {
        self.shapes.rectangle(x, y, width, height, ink);
        Ok(())
    }

    fn diagram_path(
        &mut self,
        at: Point,
        path: &yu_core::typeset::pdf::mixed::DiagramPath,
    ) -> Result<(), Error> {
        self.shapes.diagram(at, path)
    }

    fn object(&mut self, id: usize, x: f32, y: f32, size: f32, ink: Ink) {
        if self.error.is_some() {
            return;
        }
        let deck = self.deck;
        let scale = size / 1000.;
        let mut object = self.shapes.child();
        let scene = &deck.scene;
        scene.visit_placed(id, [x, y], scale, |x, y, mark, tint| {
            let ink = tint.unwrap_or(ink);
            if self.error.is_some() {
                return;
            }
            let at = Point::from_xy(x, y);
            let result = match mark {
                Mark::Rectangle([x, y, w, h], c) => {
                    object.rectangle(x, y, w, h, c);
                    Ok(())
                }
                Mark::Image(panel) => {
                    let bitmap = &deck.images[&panel.name];
                    self.pictures.push(panel.name.clone());
                    // The first relationship always points to the slide layout.
                    object.picture(
                        fit_image(panel, panel.origin(x, y), bitmap.size),
                        self.pictures.len() + 1,
                        panel.viewport.map_or([0.; 4], |v| v.trim),
                    );
                    Ok(())
                }
                Mark::Label(label) => object.text(
                    at,
                    label.turn,
                    &label.run.glyphs,
                    &deck.bodies[label.face],
                    &label.text,
                    (label.size * f64::from(scale)) as f32,
                    label.color,
                ),
                Mark::Text(i, n) => {
                    let (face, text, run) = &deck.texts.runs[i];
                    object.text(
                        at,
                        0.,
                        &run.glyphs,
                        &deck.bodies[*face],
                        text,
                        n as f32 * scale,
                        ink,
                    )
                }
                Mark::Glyph(_, _, size, Cluster::Brace(b)) => {
                    object.path(at, &b.path(size, ink), scale);
                    Ok(())
                }
                Mark::Glyph(_, _, _, cluster @ Cluster::Bars { height, weight, .. }) => {
                    for x in cluster.positions(x, scale) {
                        let start = Point::from_xy(x, y - height as f32 * scale / 2.);
                        object.stroke(start, [0, height], i32::from(weight), scale, ink);
                    }
                    Ok(())
                }
                Mark::Glyph(f, i, n, cluster) => {
                    let glyph = deck.tables[f].glyphs[i];
                    let script;
                    let face = if let Some(other) = deck.tables[f].script_at(i) {
                        script =
                            Face::parse(other.data.as_ref(), 0).expect("validated script font");
                        &script
                    } else {
                        &deck.math.as_ref().unwrap()[f]
                    };
                    cluster.positions(x, scale).try_for_each(|x| {
                        object.glyph(
                            Point::from_xy(x, y),
                            face,
                            GlyphId(glyph.id),
                            n as f32 * scale,
                            ink,
                        )
                    })
                }
                Mark::Stroke(dx, dy, width) => {
                    object.stroke(at, [dx, dy], width, scale, ink);
                    Ok(())
                }
                Mark::Path(path) => {
                    object.path(at, path, scale);
                    Ok(())
                }
            };
            self.error = result.err();
        });
        self.shapes.group(object);
    }
}
