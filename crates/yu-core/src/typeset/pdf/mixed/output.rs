//! Paint the final pages in layout order. Coordinates and em sizes are
//! points from the top left. Glyph metrics are in fractions of an em.
use super::*;

pub trait BookTarget {
    type Output;
    fn prepare(&mut self, _fonts: &[Data]) -> Result<(), Error> {
        Ok(())
    }
    fn page(
        &mut self,
        index: usize,
        settings: &Settings,
        paint: impl FnOnce(&mut dyn Page) -> Result<(), Error>,
    ) -> Result<(), Error>;
    fn finish(self) -> Result<Self::Output, Error>;
}

pub trait Page {
    /// Empty source with a nonempty glyph run is an outline-only
    /// discretionary mark. It has no selectable text.
    fn text(
        &mut self,
        at: Point,
        items: &[KrillaGlyph],
        face: usize,
        text: &str,
        size: f32,
        ink: [u8; 3],
    );
    fn rule(&mut self, x: f32, y: f32, width: f32, height: f32, ink: [u8; 3]) -> Result<(), Error>;
    fn object(&mut self, id: usize, x: f32, y: f32, size: f32, ink: [u8; 3]);
    fn link(&mut self, _rect: Rect, _page: usize, _point: Point) {}
}

pub(super) struct Pdf<F> {
    pub pdf: krilla::Document,
    pub fonts: Vec<Font>,
    pub object: F,
}

impl<F: FnMut(&mut Surface<'_>, usize, f32, f32, f32, [u8; 3])> BookTarget for Pdf<F> {
    type Output = Vec<u8>;

    fn prepare(&mut self, data: &[Data]) -> Result<(), Error> {
        self.fonts = data
            .iter()
            .map(|d| Font::new(d.clone(), 0).ok_or(Error::Font))
            .collect::<Result<_, _>>()?;
        Ok(())
    }

    fn page(
        &mut self,
        _: usize,
        s: &Settings,
        paint: impl FnOnce(&mut dyn Page) -> Result<(), Error>,
    ) -> Result<(), Error> {
        let mut page = self
            .pdf
            .start_page_with(PageSettings::from_wh(s.width, s.height).ok_or(Error::Geometry)?);
        let mut annotations = Vec::new();
        let mut surface = page.surface();
        paint(&mut PdfPage {
            surface: &mut surface,
            fonts: &self.fonts,
            annotations: &mut annotations,
            object: &mut self.object,
        })?;
        surface.finish();
        for a in annotations {
            page.add_annotation(a);
        }
        page.finish();
        Ok(())
    }

    fn finish(self) -> Result<Vec<u8>, Error> {
        self.pdf.finish().map_err(Error::Pdf)
    }
}

pub(in super::super) struct PdfPage<'a, 'p> {
    pub surface: &'a mut Surface<'p>,
    pub fonts: &'a [Font],
    pub annotations: &'a mut Vec<Annotation>,
    pub object: &'a mut dyn FnMut(&mut Surface<'_>, usize, f32, f32, f32, [u8; 3]),
}

impl Page for PdfPage<'_, '_> {
    fn text(
        &mut self,
        at: Point,
        items: &[KrillaGlyph],
        face: usize,
        text: &str,
        size: f32,
        ink: [u8; 3],
    ) {
        self.surface.set_stroke(None);
        if ink == [0; 3] {
            self.surface.set_fill(Some(Fill::default()));
        } else {
            draw::color(self.surface, ink);
        }
        self.surface.draw_glyphs(
            at,
            items,
            self.fonts[face].clone(),
            text,
            size,
            text.is_empty(),
        );
    }
    fn rule(&mut self, x: f32, y: f32, width: f32, height: f32, ink: [u8; 3]) -> Result<(), Error> {
        draw::rule(self.surface, x, y, width, height, ink)
    }
    fn object(&mut self, id: usize, x: f32, y: f32, size: f32, ink: [u8; 3]) {
        (self.object)(self.surface, id, x, y, size, ink)
    }
    fn link(&mut self, rect: Rect, page: usize, point: Point) {
        let dest = Destination::Xyz(XyzDestination::new(page, point));
        self.annotations
            .push(LinkAnnotation::new(rect, Target::Destination(dest)).into());
    }
}
