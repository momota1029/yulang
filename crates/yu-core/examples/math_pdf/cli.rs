//! The file runner uses the same layout and painting code as math_pdf.
use krilla::{Data, text::Font};
use std::{
    collections::BTreeSet,
    fs,
    io::{self, Write},
    path::Path,
};
use yu_core::effect::nominal::syntax::{SourceFile, script::DeferredBoxes};

mod bibliography;
mod flow;
pub(super) mod fonts;
mod latex;
mod measure;
#[allow(dead_code)]
mod origins;
mod painter;
mod panels;
#[cfg(not(target_family = "wasm"))]
mod pptx;
#[cfg(not(target_family = "wasm"))]
mod raster;
#[allow(dead_code)]
mod scene;
mod texts;
#[allow(dead_code)]
mod timing;

pub(super) struct Renderer {
    pub options: Vec<String>,
    pub metrics: Vec<i32>,
    font: Font,
    math_data: Data,
    table: measure::Table,
    bodies: Vec<Data>,
    texts: texts::Texts,
}

impl Renderer {
    pub fn load(mut strings: BTreeSet<String>, source: &str) -> Result<Self, String> {
        texts::reference_texts(std::iter::once(source), &mut strings);
        let read = |name| {
            let path = fonts::locate(name)?;
            fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))
        };
        let data: Data = read(fonts::MATH)?.into();
        let mut table = measure::table(data.as_ref(), fonts::SYMBOLS, true)?;
        if let Some(bytes) = fonts::script(None) {
            table.install_script(bytes);
        }
        let font = Font::new(data.clone(), 0).ok_or("invalid math font")?;
        let mut bodies = match std::env::var_os("YUMARK_BODY_FONTS").filter(|s| !s.is_empty()) {
            // Preserve the order of explicit slots, as in math_pdf --flow.
            Some(paths) => std::env::split_paths(&paths)
                .map(|path| fs::read(&path).map_err(|e| format!("{}: {e}", path.display())))
                .collect::<Result<Vec<_>, _>>()?,
            None => fonts::BODY
                .into_iter()
                .map(read)
                .collect::<Result<Vec<_>, _>>()?,
        };
        let mut options = vec!["--flow".into(), fonts::SYMBOLS.into()];
        let metrics = table.values().collect();
        if !strings.is_empty() || texts::slide_math(source) || texts::math_faces(source) {
            flow::for_formula_text(&mut bodies, source);
        }
        let texts = texts::Texts::prepare_flow(&bodies, &mut options, strings, source);
        Ok(Self {
            options,
            metrics,
            math_data: data,
            font,
            table,
            bodies: bodies.into_iter().map(Data::from).collect(),
            texts,
        })
    }
}

pub(super) fn publish(
    renderer: Result<Renderer, String>,
    source: &Path,
    text: &str,
    files: &[SourceFile],
    boxes: DeferredBoxes<'_>,
    documents: Vec<(String, String)>,
    output: Option<&str>,
) -> Result<(), String> {
    let mut remaining = documents
        .iter()
        .filter(|(_, c)| !c.starts_with("latex\n"))
        .count();
    let mut pdf = renderer.map(|r| {
        (
            r.font,
            r.math_data,
            r.table,
            r.bodies,
            flow::Layout {
                boxes,
                lines: None,
                commands: String::new(),
                files: files.to_vec(),
                texts: r.texts,
            },
        )
    });
    let tex = output.map_or_else(|| source.with_extension("tex"), Into::into);
    let slides = output.map_or_else(|| source.with_extension("pptx"), Into::into);
    for (path, mut commands) in documents {
        let presentation = commands.starts_with("pptx\n");
        let markup = commands.strip_prefix("latex\n");
        let target = if markup.is_some() {
            tex.as_path()
        } else if presentation {
            slides.as_path()
        } else {
            Path::new(&path)
        };
        if let Ok(existing) = target.canonicalize()
            && std::iter::once(source)
                .chain(files.iter().map(|f| &**f))
                .any(|input| input.canonicalize().is_ok_and(|p| p == existing))
        {
            return Err(format!(
                "refusing to overwrite source file {}",
                target.display()
            ));
        }
        let bytes = if let Some(source) = markup {
            latex::export(source)
                .map_err(|e| format!("LaTeX: {e}"))?
                .into_bytes()
        } else {
            let (font, math_data, table, bodies, layout) = pdf.as_mut().map_err(|e| e.clone())?;
            if presentation {
                commands.drain(.."pptx\n".len());
            }
            layout.commands = flow::resolve(commands, source, text, files)?;
            remaining -= 1;
            // Documents can extend their own list of faces. The underlying
            // font files stay shared, including across PDF and PPTX output.
            let bodies = if remaining == 0 {
                std::mem::take(bodies)
            } else {
                bodies.clone()
            };
            if presentation {
                #[cfg(not(target_family = "wasm"))]
                {
                    let tables = std::slice::from_ref(table);
                    let (mut scene, paragraphs, labels) = scene::Scene::flow_observed(
                        &layout.commands,
                        tables,
                        1_000_000,
                        None,
                        &layout.texts,
                        &bodies,
                    )?;
                    let mut book = scene.book.take().ok_or("missing slide page settings")?;
                    book.columns = scene.columns;
                    let target = pptx::target(
                        &scene,
                        &layout.texts,
                        tables,
                        std::slice::from_ref(math_data),
                        flow::images::load(&scene, source, target)?,
                    );
                    use yu_core::typeset::pdf::mixed;
                    mixed::layout_book_deferred(
                        &paragraphs,
                        &bodies,
                        &book,
                        2.,
                        1_000_000,
                        target,
                        mixed::BookTrace {
                            placements: None,
                            phase: &mut |_| {},
                        },
                        None,
                        Some(labels.deferred(&layout.boxes)),
                    )
                    .map_err(|e| format!("PPTX: {e:?}"))?
                }
                #[cfg(target_family = "wasm")]
                return Err("PPTX requires the native CLI".into());
            } else {
                flow::flow_pdf(
                    layout,
                    std::slice::from_ref(font),
                    std::slice::from_ref(table),
                    bodies,
                    flow::Document {
                        path: source,
                        text,
                        output: target,
                    },
                    None,
                    &mut timing::Timing::default(),
                )?
                .1
            }
        };
        save(target, &bytes).map_err(|e| format!("{}: {e}", target.display()))?;
    }
    Ok(())
}

// A failed write must not truncate a prior proof or a hard-linked input.
fn save(path: &Path, bytes: &[u8]) -> io::Result<()> {
    let parent = path
        .parent()
        .ok_or_else(|| io::Error::other("invalid output destination"))?;
    let temporary = parent.join(format!(".yulang-{}.tmp", std::process::id()));
    let mut file = fs::File::create_new(&temporary)?;
    let written = file.write_all(bytes);
    drop(file);
    let result = written.and_then(|()| fs::rename(&temporary, path));
    if result.is_err() {
        let _ = fs::remove_file(temporary);
    }
    result
}
