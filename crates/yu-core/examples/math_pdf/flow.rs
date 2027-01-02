//! Paint a checked document using the same page layout in both native tools.
use super::{
    measure::Table, origins, painter::Painter, scene::Scene, texts::Texts, timing::Timing,
};
use krilla::{Data, text::Font};
use yu_core::effect::nominal::syntax::script::DeferredBoxes;
use yu_core::typeset::pdf::{Error as PdfError, Settings, mixed};

#[cfg(not(target_family = "wasm"))]
pub(super) mod images;

pub(super) struct Document<'a> {
    pub path: &'a std::path::Path,
    pub text: &'a str,
    pub output: &'a std::path::Path,
}

pub(super) struct Layout<'a> {
    pub boxes: DeferredBoxes<'a>,
    pub lines: Option<&'a mut mixed::LineCache>,
    pub commands: String,
    pub files: Vec<yu_core::effect::nominal::syntax::SourceFile>,
    pub texts: Texts,
}

// A formula can contain a styled literal even before the first flow
// command is available. Load the same automatic faces as flow_pdf in that
// case, retaining the original sequence for explicit body arguments.
pub(super) fn for_formula_text(bodies: &mut Vec<Vec<u8>>, source: &str) {
    if bodies.len() == 2
        && (super::texts::slide_math(source)
            || super::texts::ams_text(source)
            || super::texts::sans_text(source)
            || super::texts::japanese_article(source)
                && (source.contains(r"\tex_italic[")
                    || source.contains(r"\italic[")
                    || source.contains(r"\textit[")
                    || super::texts::needs_roman(source)
                    || super::texts::math_faces(source)
                    || source.contains("<mtext")
                    || source.contains('$') && source.contains('"')))
        && let Some(roman) = super::fonts::roman(None)
        && let Some(family) = super::fonts::japanese(None)
    {
        bodies.extend(roman);
        bodies.extend(family);
    }
}

pub(super) fn flow_pdf(
    layout: &mut Layout,
    fonts: &[Font],
    tables: &[Table],
    mut bodies: Vec<Data>,
    source: Document,
    entries: Option<&mut Vec<origins::Entry>>,
    timing: &mut Timing,
) -> Result<(Scene, Vec<u8>), String> {
    // Keep all explicit body slots and the numbering of existing mtext
    // entries. Only a two-face set has the extension slots available.
    if bodies.len() == 2
        && (super::texts::english_article(&layout.commands)
            || super::texts::grid_roman(&layout.commands)
            || super::texts::extended(&layout.commands)
            || super::texts::extra_latin(&layout.commands))
        && let Some(roman) = super::fonts::roman(None)
    {
        bodies.extend(roman.into_iter().map(Data::from));
        if super::texts::extended(&layout.commands)
            && let Some(family) = super::fonts::japanese(None)
        {
            bodies.extend(family.into_iter().map(Data::from));
        }
    }
    #[cfg(not(target_family = "wasm"))]
    let prepared = images::prepare(&mut layout.commands, source.path, source.output)?;
    let texts = &layout.texts;
    let mut sites = origins::Origins::new(entries.is_some(), layout.files.clone());
    let (mut scene, paragraphs, labels) = Scene::flow_observed(
        &layout.commands,
        tables,
        1_000_000,
        Some((source.text, &mut sites)),
        texts,
        &bodies,
    )?;
    let mut record = entries.map(|entries| {
        let paragraphs = &paragraphs;
        move |placement: yu_core::typeset::pdf::Placement| {
            let anchor = paragraphs[placement.paragraph].bottom_at;
            sites.project(placement, anchor, entries)
        }
    });
    let mut book = scene.book.take().unwrap_or_else(|| {
        mixed::book::Book::symmetric(Settings {
            japanese: true,
            ..Settings::default()
        })
    });
    book.columns = scene.columns;
    // Object text and paragraph layout borrow the same body font bytes.
    let text_fonts = if texts.runs.is_empty() && !scene.has_drawing_text && scene.optical.is_none()
    {
        Vec::new()
    } else {
        bodies
            .iter()
            .map(|data| Font::new(data.clone(), 0).ok_or("invalid body font"))
            .collect::<Result<Vec<_>, _>>()?
    };
    #[cfg(not(target_family = "wasm"))]
    let images = match prepared {
        Some(images) => images,
        None => images::load(&scene, source.path, source.output)?,
    }
    .into_iter()
    .map(|(name, raster)| {
        let bitmap = raster
            .pdf()
            .map_err(|e| format!("slide image {name}: {e}"))?;
        Ok::<_, String>((name, bitmap))
    })
    .collect::<Result<_, _>>()?;
    #[cfg(target_family = "wasm")]
    if scene.images().next().is_some() {
        return Err("slide images require native PDF export".into());
    }
    let painter = Painter {
        optical: scene.optical.as_ref(),
        #[cfg(not(target_family = "wasm"))]
        images: Some(&images),
        fonts,
        tables,
        texts,
        bodies: &text_fonts,
    };
    let mut invalid = false;
    timing.end("scene");
    let bytes = mixed::layout_book_deferred(
        &paragraphs,
        &bodies,
        &book,
        book.line_clearance(),
        1_000_000,
        mixed::pdf_target(|surface, id, x, y, size, ink| {
            let scale = size / 1000.;
            scene.visit_placed(id, [x, y], scale, |x, y, mark, tint| {
                let ink = tint.unwrap_or(ink);
                invalid |= !painter.draw(surface, x, y, scale, mark, ink);
            });
        }),
        mixed::BookTrace {
            placements: record.as_mut().map(|f| f as &mut dyn FnMut(_)),
            phase: &mut |stage| timing.book(stage),
        },
        layout.lines.as_deref_mut(),
        Some(labels.deferred(&layout.boxes)),
    )
    .map_err(|e| match e {
        PdfError::Deferred(msg) => msg,
        PdfError::InsideCluster {
            paragraph, byte, ..
        } => format!(
            "paragraph {}, byte {byte}: color change inside a glyph cluster",
            paragraph + 1
        ),
        _ => format!("mixed layout: {e:?}"),
    })?;
    timing.end("pdf");
    if invalid {
        return Err("invalid line segment".into());
    }
    scene.math_samples = labels.math_samples();
    Ok((scene, bytes))
}

pub(super) fn resolve(
    commands: String,
    source: &std::path::Path,
    text: &str,
    files: &[yu_core::effect::nominal::syntax::SourceFile],
) -> Result<String, String> {
    super::bibliography::resolve(commands, &mut ()).map_err(|error| {
        if let Some((path, _, range)) = error.location(source, text, files) {
            format!("{}:{range:?}: {}", path.display(), error.message)
        } else {
            error.message
        }
    })
}
