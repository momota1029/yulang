//! Intersect link spans with visible line content after solving the layout.
use super::{Error, Geometry, Glyphs, Link};
use crate::typeset::{Document, Line};
use krilla::{
    action::LinkAction,
    annotation::{Annotation, LinkAnnotation, Target},
    color::rgb,
    geom::{PathBuilder, Point, Rect},
    paint::Fill,
    surface::Surface,
    text::{Font, KrillaGlyph},
};

pub(super) struct Mark<'a> {
    x: f32,
    width: f32,
    uri: &'a str,
}

pub(super) fn annotations<'a>(
    links: &'a [Link],
    paragraphs: &[String],
    glyphs: &[Glyphs],
    layout: &Document,
    geo: &Geometry<'_>,
) -> Result<Vec<Vec<Vec<Mark<'a>>>>, Error> {
    let mut marks: Vec<Vec<Vec<_>>> = layout
        .paragraphs
        .iter()
        .map(|p| p.lines.iter().map(|_| Vec::new()).collect())
        .collect();
    for (index, link) in links.iter().enumerate() {
        let err = |reason| Error::Link { index, reason };
        if !link.uri.parse::<http::Uri>().is_ok_and(|u| {
            u.scheme_str() == Some("https") && u.host().is_some_and(|h| !h.is_empty())
        }) {
            return Err(err("expected an absolute HTTPS URI"));
        }
        let i = link.paragraph;
        let text = paragraphs.get(i).ok_or_else(|| err("unknown paragraph"))?;
        if link.bytes.is_empty() || text.get(link.bytes.clone()).is_none() {
            return Err(err("expected a nonempty UTF-8 range"));
        }
        let g = &glyphs[i];
        let boundary = |byte| {
            g.boundary(byte).ok_or(Error::InsideCluster {
                index,
                paragraph: i,
                byte,
            })
        };
        let start = boundary(link.bytes.start)?;
        let end = boundary(link.bytes.end)?;
        let lines = &layout.paragraphs[i].lines;
        let first = lines.partition_point(|l| l.visible_end <= link.bytes.start);
        let mut placed = false;
        for (j, line) in lines.iter().enumerate().skip(first) {
            if line.source.start >= link.bytes.end {
                break;
            }
            let left = boundary(line.source.start)?;
            let a = left.max(start);
            let b = boundary(line.visible_end)?.min(end);
            if a >= b || g.position(a) == g.position(b) {
                continue;
            }
            let x = geo.settings.margin_x + (g.position(a) - g.position(left)) as f32 * geo.scale;
            let width = (g.position(b) - g.position(a)) as f32 * geo.scale;
            marks[i][j].push(Mark {
                x,
                width,
                uri: &link.uri,
            });
            placed = true;
        }
        if !placed {
            return Err(err("link has no visible advance"));
        }
    }
    Ok(marks)
}

pub(super) struct Row<'a> {
    pub text: &'a str,
    pub glyphs: &'a Glyphs,
    pub line: &'a Line,
    pub marks: &'a [Mark<'a>],
    pub row: f32,
}

pub(super) fn line(
    surface: &mut Surface<'_>,
    font: &Font,
    geo: &Geometry<'_>,
    row: Row<'_>,
    annotations: &mut Vec<Annotation>,
    observe: Option<impl FnMut(std::ops::Range<usize>, f32, f32, f32, f32)>,
) -> Result<(), Error> {
    let s = geo.settings;
    let baseline = s.margin_y + s.leading * row.row + (s.leading + geo.ascent - geo.descent) / 2.;
    let g = row.glyphs;
    // Each chosen end was already a boundary between two shaping runs.
    let a = g.boundary(row.line.source.start).ok_or(Error::Geometry)?;
    let b = g.boundary(row.line.visible_end).ok_or(Error::Geometry)?;
    debug_assert!(
        (row.line.columns as u64..=geo.width.get() as u64)
            .contains(&(g.position(b) - g.position(a)))
    );
    if a < b {
        color(surface, [30, 41, 52]);
        surface.draw_glyphs(
            Point::from_xy(s.margin_x, baseline),
            &g.items[a..b],
            font.clone(),
            row.text,
            s.size,
            false,
        );
    }
    // Multiple glyphs can belong to one indivisible input cluster. Use the
    // same adjusted pen positions and baseline as the link annotations.
    if let Some(mut observe) = observe {
        let x = |i| s.margin_x + (g.position(i) - g.position(a)) as f32 * geo.scale;
        let mut i = a;
        while i < b {
            let bytes = &g.items[i].text_range;
            let mut end = i + 1;
            while end < b && g.items[end].text_range == *bytes {
                end += 1;
            }
            if g.position(i) < g.position(end) {
                observe(
                    bytes.clone(),
                    x(i),
                    x(end),
                    baseline - geo.ascent,
                    baseline + geo.descent,
                );
            }
            i = end;
        }
    }
    for m in row.marks {
        let top = baseline - geo.ascent;
        let rect =
            Rect::from_xywh(m.x, top, m.width, geo.ascent + geo.descent).ok_or(Error::Geometry)?;
        let action = LinkAction::new(m.uri.to_owned());
        annotations.push(LinkAnnotation::new(rect, Target::Action(action.into())).into());
        rule(
            surface,
            m.x,
            baseline + geo.descent * 0.8,
            m.width,
            0.65,
            ACCENT,
        )?;
    }
    Ok(())
}

const ACCENT: [u8; 3] = [0, 119, 122];

pub(super) fn color(surface: &mut Surface<'_>, [r, g, b]: [u8; 3]) {
    surface.set_fill(Some(Fill {
        paint: rgb::Color::new(r, g, b).into(),
        ..Fill::default()
    }));
}

pub(super) fn rule(
    surface: &mut Surface<'_>,
    x: f32,
    y: f32,
    w: f32,
    h: f32,
    c: [u8; 3],
) -> Result<(), Error> {
    let mut path = PathBuilder::new();
    path.push_rect(Rect::from_xywh(x, y, w, h).ok_or(Error::Geometry)?);
    color(surface, c);
    surface.draw_path(&path.finish().ok_or(Error::Geometry)?);
    Ok(())
}

/// Running matter stays inside the reserved margins and never contributes
/// to the body line count.
pub(super) fn margin_label(
    surface: &mut Surface<'_>,
    font: &Font,
    geo: &Geometry<'_>,
    text: &str,
    glyphs: &(Vec<KrillaGlyph>, u64),
    folio: bool,
) -> Result<(), Error> {
    let s = geo.settings;
    Margin {
        left: s.margin_x,
        width: s.width - 2. * s.margin_x,
        space: s.margin_y,
        align: if folio { 1. } else { 0. },
        folio,
    }
    .paint(
        &mut super::mixed::output::PdfPage {
            surface,
            unscaled: Vec::new(),
            fonts: std::slice::from_ref(font),
            annotations: &mut vec![],
            object: &mut |_, _, _, _, _, _| unreachable!(),
        },
        font.units_per_em(),
        geo,
        text,
        glyphs,
    )
}

pub(super) struct Margin {
    pub left: f32,
    pub width: f32,
    pub space: f32,
    pub align: f32,
    pub folio: bool,
}

impl Margin {
    pub fn paint(
        self,
        page: &mut dyn super::mixed::Page,
        em: f32,
        geo: &Geometry<'_>,
        text: &str,
        (items, advance): &(Vec<KrillaGlyph>, u64),
    ) -> Result<(), Error> {
        let Self {
            left,
            width,
            space,
            align,
            folio,
        } = self;
        let s = geo.settings;
        if space < 2. * s.leading {
            return Err(Error::Furniture("insufficient page margin".into()));
        }
        let (size, y) = if folio {
            (s.size, s.height - space * 0.45)
        } else {
            (s.size * 1.05, space * 0.55)
        };
        let len = *advance as f32 * size / em;
        if len > width {
            return Err(Error::Furniture("label too wide".into()));
        }
        let x = if align == 1. {
            left + width - len
        } else {
            left + align * (width - len)
        };
        if !items.is_empty() {
            page.text(Point::from_xy(x, y), items, 0, text, size, ACCENT);
        }
        if !folio {
            let top = y + s.size * 0.85;
            page.rule(left, top, width, 0.45, [161, 187, 186])?;
            page.rule(left, top - 0.55, width * 0.09, 1.55, ACCENT)?;
        }
        Ok(())
    }
}
