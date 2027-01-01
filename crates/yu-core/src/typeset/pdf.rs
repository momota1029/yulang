//! Horizontal PDF output from rendered text and optional premeasured boxes.
//! Layout uses integer font units. PDF coordinates are points from the top left.
use super::{Mode, Policy, Weighted, layout_by};
use krilla::{Data, metadata::Metadata, page::PageSettings, text::Font};
use serde::Deserialize;
use shape::{Glyphs, Shaper};
use std::{num::NonZeroU32, ops::Range};

mod draw;
pub mod mixed;
mod shape;
pub use shape::{FormulaShaper, FormulaText};
mod spacing;
pub(crate) mod words;
pub use spacing::{
    JAPANESE_CLOSE, JAPANESE_OPEN, is_japanese_arrow, is_letter as is_japanese_letter,
};

/// Dimensions in PDF points. Margins are symmetric on each axis.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields, default)]
pub struct Settings {
    pub width: f32,
    pub height: f32,
    pub margin_x: f32,
    pub margin_y: f32,
    pub size: f32,
    pub leading: f32,
    pub running_title: Option<String>,
    pub folios: bool,
    pub joint: bool,
    pub japanese: bool,
    /// A typed manuscript always requests the weighted joint optimizer.
    /// The flags identify headings in paragraph order.
    #[serde(skip)]
    pub manuscript: Option<(Policy, Vec<bool>)>,
}

impl Default for Settings {
    fn default() -> Self {
        Self {
            width: 419.53,
            height: 595.28,
            margin_x: 48.,
            margin_y: 68.,
            size: 11.,
            leading: 19.,
            running_title: None,
            folios: true,
            joint: false,
            japanese: false,
            manuscript: None,
        }
    }
}

/// Zero-based paragraph and half-open UTF-8 byte range in its rendered string.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Link {
    pub paragraph: usize,
    pub bytes: Range<usize>,
    pub uri: String,
}

#[derive(Debug)]
pub enum Error {
    Font,
    Geometry,
    Empty,
    MissingGlyph {
        paragraph: usize,
        bytes: Range<usize>,
        text: String,
    },
    Direction {
        paragraph: usize,
        byte: usize,
    },
    Overflow,
    Layout(super::Error),
    Link {
        index: usize,
        reason: &'static str,
    },
    InsideCluster {
        index: usize,
        paragraph: usize,
        byte: usize,
    },
    Furniture(String),
    Deferred(String),
    Pdf(krilla::error::KrillaError),
}

impl From<super::Error> for Error {
    fn from(e: super::Error) -> Self {
        Self::Layout(e)
    }
}

/// Use the first face in the supplied font. Links are positioned after
/// line breaking and cannot influence the chosen glyphs or page count.
pub fn render(
    paragraphs: &[String],
    font: Vec<u8>,
    settings: &Settings,
    links: &[Link],
    max_pieces: usize,
) -> Result<Vec<u8>, Error> {
    render_with_positions(paragraphs, font, settings, links, max_pieces, None)
}

/// One visible shaping cluster, with a half-open advance box in points.
/// Paragraph, row and page are zero-based. A ligature owns its entire range.
/// These are layout coordinates, independent of the PDF's internal text encoding.
#[derive(Clone, Debug, PartialEq, serde::Serialize)]
pub struct Placement {
    pub paragraph: usize,
    pub bytes: Range<usize>,
    pub page: usize,
    pub row: usize,
    pub left: f32,
    pub right: f32,
    pub top: f32,
    pub bottom: f32,
}

/// Report body clusters in drawing order. Discard the observations on error.
/// A no-op observer requires no extra storage and no separate pass over the PDF.
pub fn render_with_positions(
    paragraphs: &[String],
    font: Vec<u8>,
    settings: &Settings,
    links: &[Link],
    max_pieces: usize,
    mut observe: Option<&mut dyn FnMut(Placement)>,
) -> Result<Vec<u8>, Error> {
    if paragraphs.is_empty() {
        return Err(Error::Empty);
    }
    if paragraphs.len() > max_pieces {
        return Err(super::Error::PieceLimit.into());
    }
    let data: Data = font.into();
    let font = Font::new(data.clone(), 0).ok_or(Error::Font)?;
    let mut shaper = Shaper::new(data.as_ref())?;
    let geometry = Geometry::new(settings, &shaper)?;
    let mut shaped: Vec<_> = (0..paragraphs.len()).map(|_| Glyphs::default()).collect();
    let em = shaper.face.units_per_em() as usize;
    let mode = match &settings.manuscript {
        Some((policy, headings)) => Mode::Weighted(Weighted {
            policy: *policy,
            headings,
            em: em as u32,
            height: geometry.height,
        }),
        None if settings.joint => Mode::Joint,
        None => Mode::Staged,
    };
    let layout = layout_by(
        paragraphs,
        geometry.width,
        geometry.rows,
        max_pieces,
        mode,
        |i, offset, text| {
            let g = &mut shaped[i];
            let start = g.items.len();
            let width = shaper.append(g, i, offset, text)?;
            if settings.japanese {
                Ok::<_, Error>(spacing::measure(
                    g,
                    &paragraphs[i],
                    start,
                    width,
                    |_, _, _| em as u32,
                ))
            } else {
                Ok(super::Advance::plain(width))
            }
        },
    )?;
    if settings.japanese {
        for ((p, g), text) in layout.paragraphs.iter().zip(&mut shaped).zip(paragraphs) {
            spacing::align(g, text, p, |_| Some(geometry.width.get()), |_| em as f64)?;
        }
    }
    let marks = draw::annotations(links, paragraphs, &shaped, &layout, &geometry)?;
    let header = settings
        .running_title
        .as_deref()
        .map(|title| shaper.label(title))
        .transpose()?;
    let mut pdf = krilla::Document::new();
    if let Some(title) = &settings.running_title {
        pdf.set_metadata(Metadata::default().title(title.clone()));
    }
    let mut lines = layout
        .paragraphs
        .iter()
        .enumerate()
        .flat_map(|(i, p)| p.lines.iter().enumerate().map(move |(j, l)| (i, j, l)));
    for (page_index, &count) in layout.pages.lines.iter().enumerate() {
        let paper =
            PageSettings::from_wh(settings.width, settings.height).ok_or(Error::Geometry)?;
        let mut page = pdf.start_page_with(paper);
        let mut surface = page.surface();
        if let (Some(title), Some(glyphs)) = (&settings.running_title, &header) {
            draw::margin_label(&mut surface, &font, &geometry, title, glyphs, false)?;
        }
        let mut annotations = Vec::new();
        let mut spacing = 0;
        let (gap, extra) = if let Mode::Weighted(w) = mode {
            let num = lines
                .clone()
                .take(count as usize)
                .skip(1)
                .filter(|(_, j, _)| *j == 0)
                .count();
            let (total, _) = w
                .policy
                .close(w.height, count as usize, num)
                .ok_or(Error::Geometry)?;
            let share = total.checked_div(num as u64).unwrap_or(0);
            (share, total - share * num as u64)
        } else {
            (0, 0)
        };
        for (row, (i, j, line)) in lines.by_ref().take(count as usize).enumerate() {
            if row > 0 && j == 0 {
                spacing += 1;
            }
            let offset = spacing * gap + extra.min(spacing);
            draw::line(
                &mut surface,
                &font,
                &geometry,
                draw::Row {
                    text: &paragraphs[i],
                    glyphs: &shaped[i],
                    line,
                    marks: &marks[i][j],
                    row: row as f32 + offset as f32 / 1000.,
                },
                &mut annotations,
                observe.as_deref_mut().map(|f| {
                    move |bytes, left, right, top, bottom| {
                        f(Placement {
                            paragraph: i,
                            bytes,
                            page: page_index,
                            row,
                            left,
                            right,
                            top,
                            bottom,
                        })
                    }
                }),
            )?;
        }
        if settings.folios {
            let folio = (page_index + 1).to_string();
            draw::margin_label(
                &mut surface,
                &font,
                &geometry,
                &folio,
                &shaper.label(&folio)?,
                true,
            )?;
        }
        surface.finish();
        for annotation in annotations {
            page.add_annotation(annotation);
        }
        page.finish();
    }
    pdf.finish().map_err(Error::Pdf)
}

struct Geometry<'a> {
    settings: &'a Settings,
    breaks: mixed::book::BreakPolicy,
    /// Extra room for a single display extending into the right margin.
    /// Zero for narrow columns, slides and unframed text.
    display_margin: u32,
    /// Safe overhang for an inline formula ending a Japanese prose line.
    /// None outside automatic, single-column composition.
    inline_margin: Option<u32>,
    /// Additional room on the left for an unnumbered display after
    /// exhausting the right margin. Both are in shaping units.
    display_shift: u32,
    width: NonZeroU32,
    /// Unrounded line width in PDF points, before the shaper's grid.
    measure: f64,
    rows: NonZeroU32,
    height: u64,
    scale: f32,
    ascent: f32,
    descent: f32,
    frame: Option<mixed::book::TextFrame>,
}

impl<'a> Geometry<'a> {
    fn new(s: &'a Settings, shaper: &Shaper<'_, '_>) -> Result<Self, Error> {
        if (s.running_title.is_some() || s.folios) && s.margin_y < 2. * s.leading {
            return Err(Error::Geometry);
        }
        Self::for_body(
            s,
            shaper,
            s.width as f64 - 2. * s.margin_x as f64,
            s.height - 2. * s.margin_y,
            None,
        )
    }

    fn for_body(
        s: &'a Settings,
        shaper: &Shaper<'_, '_>,
        width: f64,
        height: f32,
        frame: Option<mixed::book::TextFrame>,
    ) -> Result<Self, Error> {
        if ![s.width, s.height, s.margin_x, s.margin_y, s.size, s.leading]
            .into_iter()
            .all(|x| x.is_finite() && x >= 0.)
            || s.size == 0.
            || s.leading == 0.
            || s.width > 14400.
            || s.height > 14400.
        {
            return Err(Error::Geometry);
        }
        let scale = s.size / shaper.face.units_per_em() as f32;
        let (ascent, descent) = match frame {
            Some(f) => {
                let above = f32::from(f.ascent) * s.size / 1000.;
                (above, s.size - above)
            }
            None => (
                shaper.face.ascender() as f32 * scale,
                -(shaper.face.descender() as f32) * scale,
            ),
        };
        let units = (width * shaper.face.units_per_em() as f64 / s.size as f64).floor();
        let available = height as f64 / s.leading as f64;
        let count = if frame.is_some() {
            // ArticleFrame.height counts intervals between baselines.
            1. + ((f64::from(height) - f64::from(s.size)) / f64::from(s.leading)).floor()
        } else {
            available.floor()
        };
        if units > u32::MAX as f64
            || count > u32::MAX as f64
            || ascent + descent > s.leading
            || ascent <= 0.
            || descent < 0.
        {
            return Err(Error::Geometry);
        }
        Ok(Self {
            settings: s,
            breaks: mixed::book::BreakPolicy::default(),
            display_margin: 0,
            inline_margin: None,
            display_shift: 0,
            height: (available * 1000.).floor() as u64,
            width: NonZeroU32::new(units as u32).ok_or(Error::Geometry)?,
            measure: width,
            rows: NonZeroU32::new(count as u32).ok_or(Error::Geometry)?,
            scale,
            ascent,
            descent,
            frame,
        })
    }
}
