//! Paint the final pages in layout order. Coordinates and em sizes are
//! points from the top left. Glyph metrics are in fractions of an em.
use super::*;
mod ball;
pub use ball::SlideBall;

pub trait BookTarget {
    type Output;
    /// Physical ranges after the final line breaks, including overlays.
    fn slide_pages(&mut self, _pages: &[std::ops::Range<usize>]) {}
    /// Hierarchy with destinations expressed in physical pages.
    fn bookmarks(&mut self, _outline: krilla::outline::Outline) {}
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

/// A path relative to an editable graph origin in physical PDF points.
/// The positions are computed only after the node labels have been shaped.
#[derive(Clone, Debug, PartialEq)]
pub struct DiagramPath {
    pub points: Vec<[f32; 2]>,
    pub closed: bool,
    pub width: f32,
    pub ink: [u8; 3],
    pub fill: Option<[u8; 3]>,
    pub dash: Option<[f32; 2]>,
}
impl DiagramPath {
    pub fn svg(&self) -> String {
        use std::fmt::Write;
        let mut text = String::new();
        for (i, [x, y]) in self.points.iter().enumerate() {
            let op = if i == 0 { 'M' } else { 'L' };
            let _ = write!(text, "{op}{x:.4} {y:.4}");
        }
        if self.closed {
            text.push('Z');
        }
        text
    }
}

/// Panel behind a slide paragraph after column and overlay placement.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SlideLayer {
    pub x: f32,
    pub y: f32,
    pub width: f32,
    pub height: f32,
    pub ink: [u8; 3],
    pub radii: [f32; 2],
    /// Lower color of a Beamer block's transition below the heading.
    pub transition: Option<[u8; 3]>,
}

/// One entry per source paragraph. Consecutive entries can share a cell.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SlideCell {
    pub row: usize,
    pub column: usize,
    pub span: usize,
    pub side: Option<Alignment>,
    pub stack: bool,
    pub before: japanese::imported::Rule,
    pub after: japanese::imported::Rule,
    /// Trailing strokes in the first line's rules that belong to the
    /// grid, following any outer callout borders.
    pub grid_strokes: usize,
    pub gap: f32,
    pub space_after: f32,
}

/// The complete table at its final origin, in physical PDF points. This
/// preserves the validated layout even when the first cell wraps or stacks.
#[derive(Clone, Debug, PartialEq)]
pub struct SlideTable {
    pub x: f32,
    pub y: f32,
    pub width: f32,
    pub em: f32,
    pub leading: f32,
    pub spec: japanese::imported::Spec,
    pub columns: Vec<japanese::imported::Col>,
    pub cells: Vec<SlideCell>,
}

#[derive(Clone, Debug, Default)]
pub struct SlideLine {
    pub x: f32,
    pub baseline: f32,
    /// Physical descent in points for a panel aligned to a table row.
    pub depth: f32,
    pub width: f32,
    pub start: usize,
    pub end: usize,
    /// Optical design size in PDF points, before script scaling.
    pub em: f32,
    /// Left, top and available width of a display with row tags.
    pub display: Option<[f32; 3]>,
    /// Byte offsets and horizontal origins of runs following the first.
    pub anchors: Vec<(usize, f32)>,
    /// The native byte lengths of resolved references, once per paragraph.
    pub references: Vec<Range<usize>>,
    /// Extra object boundaries inside a single inline formula, once per paragraph.
    pub inline_cuts: Vec<usize>,
    pub layer: Option<SlideLayer>,
    /// Present on the first physical line of the whole table only.
    pub table: Option<Box<SlideTable>>,
    /// Tabular strokes laid out on the same grid as the editable cells.
    pub rules: Vec<SlideLayer>,
    pub marker_raise: f32,
}

pub trait Page {
    /// Projected list marker after the final line breaks and reveal steps.
    fn slide_ball(&mut self, ball: SlideBall) -> Result<(), Error> {
        ball.paths(|at, path| self.diagram_path(at, path))
    }
    /// Final font size of a display, after fitting to its text column.
    fn display_size(&mut self, _paragraph: usize, _size: f32) {}
    /// Origins of the final slide lines, once per logical paragraph even
    /// with multiple reveals. Other page consumers need no extra storage.
    fn slide_line(&mut self, _paragraph: usize, _line: SlideLine) {}
    /// A nonzero angle rotates the following row about a point in paper
    /// coordinates. The compositor emits a matching zero to restore it.
    fn rotate_row(&mut self, _at: Point, _angle: f32) {}
    fn diagram_path(&mut self, _at: Point, _path: &DiagramPath) -> Result<(), Error> {
        Err(Error::Furniture(
            "this output does not support diagram paths".into(),
        ))
    }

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
    /// The glyph advances and run origin already include the line's
    /// expansion. Scale only the ink horizontally, in thousandths. A
    /// consumer interested only in text positions can ignore this.
    #[allow(clippy::too_many_arguments)]
    fn expanded_text(
        &mut self,
        at: Point,
        items: &[KrillaGlyph],
        face: usize,
        text: &str,
        size: f32,
        ink: [u8; 3],
        _expansion: i8,
    ) {
        self.text(at, items, face, text, size, ink);
    }
    fn rule(&mut self, x: f32, y: f32, width: f32, height: f32, ink: [u8; 3]) -> Result<(), Error>;
    fn object(&mut self, id: usize, x: f32, y: f32, size: f32, ink: [u8; 3]);
    /// One expandable glyph in an inline formula. Scale from its own
    /// origin. All the following positions already account for this change.
    fn expanded_object(
        &mut self,
        id: usize,
        x: f32,
        y: f32,
        size: f32,
        ink: [u8; 3],
        _expansion: i8,
    ) {
        self.object(id, x, y, size, ink);
    }
    fn web_link(&mut self, _rect: Rect, _uri: &str) {}
    fn link(&mut self, _rect: Rect, _page: usize, _point: Point) {}
    /// The same logical link can span lines. Keep its identity through painting
    /// so a reader need not compare titles or rounded physical destinations.
    fn internal_link(
        &mut self,
        rect: Rect,
        page: usize,
        point: Point,
        _source: usize,
        _glyph: Option<(usize, usize)>,
        _target: usize,
    ) {
        self.link(rect, page, point);
    }
}

pub(super) struct Pdf<F> {
    pub pdf: krilla::Document,
    pub fonts: Vec<Font>,
    pub object: F,
}

impl<F: FnMut(&mut Surface<'_>, usize, f32, f32, f32, [u8; 3])> BookTarget for Pdf<F> {
    type Output = Vec<u8>;

    fn bookmarks(&mut self, outline: krilla::outline::Outline) {
        self.pdf.set_outline(outline);
    }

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
            unscaled: Vec::new(),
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
    pub unscaled: Vec<KrillaGlyph>,
    pub fonts: &'a [Font],
    pub annotations: &'a mut Vec<Annotation>,
    pub object: &'a mut dyn FnMut(&mut Surface<'_>, usize, f32, f32, f32, [u8; 3]),
}

impl Page for PdfPage<'_, '_> {
    fn slide_ball(&mut self, ball: SlideBall) -> Result<(), Error> {
        ball.paint(self.surface)
    }
    fn rotate_row(&mut self, at: Point, angle: f32) {
        if angle == 0. {
            self.surface.pop();
        } else {
            let (s, c) = angle.sin_cos();
            self.surface
                .push_transform(&krilla::geom::Transform::from_row(
                    c,
                    s,
                    -s,
                    c,
                    at.x * (1. - c) + at.y * s,
                    at.y * (1. - c) - at.x * s,
                ));
        }
    }
    fn diagram_path(&mut self, at: Point, path: &DiagramPath) -> Result<(), Error> {
        use krilla::{
            color::rgb,
            geom::PathBuilder,
            paint::{LineJoin, Stroke, StrokeDash},
        };
        let mut builder = PathBuilder::new();
        for (i, &[x, y]) in path.points.iter().enumerate() {
            if i == 0 {
                builder.move_to(at.x + x, at.y + y);
            } else {
                builder.line_to(at.x + x, at.y + y);
            }
        }
        if path.closed {
            builder.close();
        }
        let shape = builder.finish().ok_or(Error::Geometry)?;
        let color = |[r, g, b]: [u8; 3]| rgb::Color::new(r, g, b).into();
        self.surface.set_fill(path.fill.map(|ink| Fill {
            paint: color(ink),
            ..Fill::default()
        }));
        self.surface.set_stroke((path.width > 0.).then(|| Stroke {
            width: path.width,
            paint: color(path.ink),
            line_join: LineJoin::Round,
            dash: path.dash.map(|d| StrokeDash {
                array: d.to_vec(),
                offset: 0.,
            }),
            ..Stroke::default()
        }));
        self.surface.draw_path(&shape);
        self.surface.set_stroke(None);
        Ok(())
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
        self.expanded_text(at, items, face, text, size, ink, 0);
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
        self.surface.set_stroke(None);
        if ink == [0; 3] {
            self.surface.set_fill(Some(Fill::default()));
        } else {
            draw::color(self.surface, ink);
        }
        let items = if expansion != 0 {
            let scale = 1. + f32::from(expansion) / 1000.;
            // The PDF transform also scales the current point. Undo that
            // part for the advances, retaining the original text ranges.
            self.surface
                .push_transform(&krilla::geom::Transform::from_row(
                    scale,
                    0.,
                    0.,
                    1.,
                    at.x * (1. - scale),
                    0.,
                ));
            self.unscaled.clear();
            self.unscaled.extend_from_slice(items);
            for g in &mut self.unscaled {
                g.x_advance /= scale;
            }
            &self.unscaled[..]
        } else {
            items
        };
        self.surface.draw_glyphs(
            at,
            items,
            self.fonts[face].clone(),
            text,
            size,
            text.is_empty(),
        );
        if expansion != 0 {
            self.surface.pop();
        }
    }
    fn rule(&mut self, x: f32, y: f32, width: f32, height: f32, ink: [u8; 3]) -> Result<(), Error> {
        draw::rule(self.surface, x, y, width, height, ink)
    }
    fn object(&mut self, id: usize, x: f32, y: f32, size: f32, ink: [u8; 3]) {
        (self.object)(self.surface, id, x, y, size, ink)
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
        let scale = 1. + f32::from(expansion) / 1000.;
        self.surface
            .push_transform(&krilla::geom::Transform::from_row(
                scale,
                0.,
                0.,
                1.,
                x * (1. - scale),
                0.,
            ));
        self.object(id, x, y, size, ink);
        self.surface.pop();
    }
    fn web_link(&mut self, rect: Rect, uri: &str) {
        let action = krilla::action::LinkAction::new(uri.to_owned());
        self.annotations
            .push(LinkAnnotation::new(rect, Target::Action(action.into())).into());
    }
    fn link(&mut self, rect: Rect, page: usize, point: Point) {
        let dest = Destination::Xyz(XyzDestination::new(page, point));
        self.annotations
            .push(LinkAnnotation::new(rect, Target::Destination(dest)).into());
    }
}
