//! Horizontal, single-font PDF output from already rendered text.
//! Layout uses integer font units. PDF coordinates are points from the top left.
use super::layout_by;
use krilla::{Data, metadata::Metadata, page::PageSettings, text::Font};
use serde::Deserialize;
use shape::{Glyphs, Shaper};
use std::{num::NonZeroU32, ops::Range};

mod draw;
mod shape;
mod spacing;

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
    let layout = layout_by(
        paragraphs,
        geometry.width,
        geometry.rows,
        max_pieces,
        settings.joint,
        |i, offset, text| {
            let g = &mut shaped[i];
            let start = g.items.len();
            let width = shaper.append(g, i, offset, text)?;
            if settings.japanese {
                Ok::<_, Error>(spacing::measure(g, &paragraphs[i], start, width, em))
            } else {
                Ok(super::Advance::plain(width))
            }
        },
    )?;
    if settings.japanese {
        for ((p, g), text) in layout.paragraphs.iter().zip(&mut shaped).zip(paragraphs) {
            spacing::align(g, text, p, geometry.width.get(), em)?;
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
        for (row, (i, j, line)) in lines.by_ref().take(count as usize).enumerate() {
            draw::line(
                &mut surface,
                &font,
                &geometry,
                draw::Row {
                    text: &paragraphs[i],
                    glyphs: &shaped[i],
                    line,
                    marks: &marks[i][j],
                    row,
                },
                &mut annotations,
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
    width: NonZeroU32,
    rows: NonZeroU32,
    scale: f32,
    ascent: f32,
    descent: f32,
}

impl<'a> Geometry<'a> {
    fn new(s: &'a Settings, shaper: &Shaper<'_, '_>) -> Result<Self, Error> {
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
        let ascent = shaper.face.ascender() as f32 * scale;
        let descent = -(shaper.face.descender() as f32) * scale;
        let units = ((s.width as f64 - 2. * s.margin_x as f64) * shaper.face.units_per_em() as f64
            / s.size as f64)
            .floor();
        let count = ((s.height - 2. * s.margin_y) as f64 / s.leading as f64).floor();
        if units > u32::MAX as f64
            || count > u32::MAX as f64
            || ascent + descent > s.leading
            || ascent <= 0.
            || descent < 0.
            || ((s.running_title.is_some() || s.folios) && s.margin_y < 2. * s.leading)
        {
            return Err(Error::Geometry);
        }
        Ok(Self {
            settings: s,
            width: NonZeroU32::new(units as u32).ok_or(Error::Geometry)?,
            rows: NonZeroU32::new(count as u32).ok_or(Error::Geometry)?,
            scale,
            ascent,
            descent,
        })
    }
}
