//! Execute the Yulang program on every build, then paint its immutable boxes.
//! Usage: math_pdf [--session] --html SOURCE.yu OUTPUT.html
//!        math_pdf [--layout] SOURCE.yu OUTPUT.pdf SYMBOLS FONT [FONT ...]
//!        math_pdf [--session] [--timings] [--map] --flow SOURCE.yu OUTPUT.pdf SYMBOLS MATH_FONT BODY_FONT [--math FILE | --body FILE] ...
#[path = "../../native/allocator.rs"]
mod allocator;
mod bibliography;
mod html;
mod measure;
mod origins;
mod panels;
mod scene;
mod session;
mod texts;
mod timing;
use texts::Texts;
use timing::Timing;

use krilla::surface::Surface;
use krilla::{
    Data,
    color::rgb,
    geom::{PathBuilder, Point},
    page::PageSettings,
    paint::{Fill, Stroke},
    text::{Font, GlyphId, KrillaGlyph},
};
use measure::Table;
use scene::{Mark, Scene};
use std::{env, fs, path::Path};
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{DeferredBoxes, Host, Script},
};
use yu_core::typeset::pdf::{Error as PdfError, Settings, mixed};

// The proof sheet uses a single size. All positions are in thousandths of an em.
const SIZE: f32 = 36.;
const SCALE: f32 = SIZE / 1000.;

struct Painter<'a> {
    texts: &'a Texts,
    bodies: &'a [Font],
    fonts: &'a [Font],
    tables: &'a [Table],
}

impl Painter<'_> {
    fn draw(
        &self,
        surface: &mut Surface<'_>,
        x: f32,
        y: f32,
        scale: f32,
        mark: Mark,
        ink: [u8; 3],
    ) -> bool {
        let fonts = self.fonts;
        let tables = self.tables;
        let [r, g, b] = ink;
        let mut fill = Fill::default();
        if ink != [0; 3] {
            fill.paint = rgb::Color::new(r, g, b).into();
        }
        match mark {
            Mark::Text(id, size) => {
                let Some((face, text, run)) = self.texts.runs.get(id) else {
                    return false;
                };
                surface.set_stroke(None);
                surface.set_fill(Some(fill));
                surface.draw_glyphs(
                    Point::from_xy(x, y),
                    &run.glyphs,
                    self.bodies[*face].clone(),
                    text,
                    size as f32 * scale,
                    false,
                );
            }
            Mark::Glyph(f, i, size) => {
                let g = tables[f].glyphs[i];
                let mut bytes = [0u8; 4];
                let text = g.symbol.encode_utf8(&mut bytes);
                let glyph = KrillaGlyph::new(
                    GlyphId::new(g.id.into()),
                    g.advance,
                    0.,
                    0.,
                    0.,
                    0..text.len(),
                    None,
                );
                surface.set_stroke(None);
                surface.set_fill(Some(fill));
                surface.draw_glyphs(
                    Point::from_xy(x, y),
                    &[glyph],
                    fonts[f].clone(),
                    text,
                    size as f32 * scale,
                    g.outline,
                );
            }
            Mark::Stroke(dx, dy, width) => {
                surface.set_fill(None);
                surface.set_stroke(Some(Stroke {
                    paint: fill.paint,
                    width: width as f32 * scale,
                    ..Stroke::default()
                }));
                let mut path = PathBuilder::new();
                path.move_to(x, y);
                path.line_to(x + dx as f32 * scale, y + dy as f32 * scale);
                if let Some(path) = path.finish() {
                    surface.draw_path(&path);
                } else {
                    return false;
                }
            }
        }
        true
    }
}

fn paint(scene: &Scene, fonts: &[Font], tables: &[Table]) -> Result<Vec<u8>, String> {
    let mut pdf = krilla::Document::new();
    let mut page =
        pdf.start_page_with(PageSettings::from_wh(419.53, 595.28).ok_or("page dimensions")?);
    let mut surface = page.surface();
    let painter = Painter {
        fonts,
        tables,
        texts: &Texts::default(),
        bodies: &[],
    };
    let mut invalid = false;
    scene.visit(|x, y, mark| {
        let x = x as f32 * SCALE;
        let y = y as f32 * SCALE;
        invalid |= !painter.draw(&mut surface, x, y, SCALE, mark, [0; 3]);
    });
    surface.finish();
    page.finish();
    if invalid {
        return Err("invalid line segment".into());
    }
    pdf.finish().map_err(|e| format!("PDF: {e:?}"))
}

struct Layout<'a> {
    boxes: DeferredBoxes<'a>,
    lines: Option<&'a mut mixed::LineCache>,
    commands: String,
    files: Vec<yu_core::effect::nominal::syntax::SourceFile>,
    texts: Texts,
}

fn layout<'a>(
    source: &Path,
    text: &str,
    args: &mut Vec<String>,
    bodies: &[Vec<u8>],
    mapping: bool,
    timing: &mut Timing,
    session: Option<&'a mut session::Editor>,
    single: &'a mut Option<Script>,
) -> Result<Layout<'a>, String> {
    let lib = Prelude::standard().map_err(|e| format!("prelude: {e:?}"))?;
    timing.end("prelude");
    let mut strings = std::collections::BTreeSet::new();
    let diagnostic = |e: yu_core::effect::nominal::syntax::Diagnostic| {
        format!(
            "{}:{:?}: {:?}",
            e.source.as_deref().unwrap_or(source).display(),
            e.range,
            e.cause
        )
    };
    let (script, lines) = if let Some(editor) = session {
        let (script, lines) = editor
            .compile(text.into(), &mut strings)
            .map_err(diagnostic)?;
        (script, Some(lines))
    } else {
        let compiled = if mapping && bodies.is_empty() {
            lib.compile_with_render_sites(text.into(), source, "paper", "site")
        } else if mapping {
            lib.compile_with_math_literals(text.into(), source, "paper", "site", |s| {
                strings.insert(s.to_owned());
            })
        } else {
            lib.compile_at(text.into(), Some(source), false)
        }
        .map_err(diagnostic)?;
        (&*single.insert(compiled), None)
    };
    timing.end("compile");
    let texts = Texts::prepare(bodies.iter().map(Vec::as_slice), args, strings);
    let mut commands = Vec::new();
    let (_, boxes) = script
        .run_with_resources(&mut commands, 65_536, Host::Native, args, |name| {
            let path = source.with_file_name(name);
            fs::read_to_string(&path)
                .map(Into::into)
                .map_err(|e| format!("resource {}: {e}", path.display()))
        })
        .map_err(|e| format!("run: {e:?}"))?;
    timing.end("execute");
    let output = bibliography::resolve(String::from_utf8(commands).map_err(|e| e.to_string())?);
    timing.end("references");
    Ok(Layout {
        boxes,
        lines,
        commands: output?,
        texts,
        files: script.render_sources().to_vec(),
    })
}

fn flow_pdf(
    layout: Layout,
    fonts: &[Font],
    tables: &[Table],
    bodies: Vec<Vec<u8>>,
    source: &str,
    entries: Option<&mut Vec<origins::Entry>>,
    timing: &mut Timing,
) -> Result<(Scene, Vec<u8>), String> {
    let texts = layout.texts;
    let mut sites = origins::Origins::new(entries.is_some(), layout.files);
    let (mut scene, paragraphs, labels) = Scene::flow_observed(
        &layout.commands,
        tables,
        1_000_000,
        Some((source, &mut sites)),
        &texts,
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
    let text_fonts = if texts.runs.is_empty() {
        Vec::new()
    } else {
        bodies
            .iter()
            .map(|data| Font::new(data.clone().into(), 0).ok_or("invalid body font"))
            .collect::<Result<Vec<_>, _>>()?
    };
    let painter = Painter {
        fonts,
        tables,
        texts: &texts,
        bodies: &text_fonts,
    };
    let mut invalid = false;
    timing.end("scene");
    let bytes = mixed::render_book_deferred(
        &paragraphs,
        bodies,
        &book,
        2.,
        1_000_000,
        |surface, id, x, y, size, ink| {
            let scale = size / 1000.;
            scene.visit_box(id, |dx, dy, mark| {
                invalid |= !painter.draw(
                    surface,
                    x + dx as f32 * scale,
                    y + dy as f32 * scale,
                    scale,
                    mark,
                    ink,
                );
            });
        },
        mixed::BookTrace {
            placements: record.as_mut().map(|f| f as &mut dyn FnMut(_)),
            phase: &mut |stage| timing.book(stage),
        },
        layout.lines,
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
    Ok((scene, bytes))
}

fn main() -> Result<(), String> {
    // The template compiler descends through nested handlers and loops
    // before emitting the iterative drawing program. In debug builds these
    // frames alone exceed the common 8 MiB process stack.
    std::thread::Builder::new()
        .name("math_pdf".into())
        .stack_size(32 * 1024 * 1024)
        .spawn(run)
        .map_err(|e| e.to_string())?
        .join()
        .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
}

fn run() -> Result<(), String> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    if args.first().is_some_and(|arg| arg == "--session") {
        return session::run(&args[1..]);
    }
    build(&args, None)
}

fn build(
    args: &[std::ffi::OsString],
    mut session: Option<&mut session::Editor>,
) -> Result<(), String> {
    let mut single = None;
    if let [mode, source, output] = args
        && mode == "--html"
    {
        let input = fs::read_to_string(source).map_err(|e| e.to_string())?;
        let rendered = layout(
            Path::new(source),
            &input,
            &mut vec!["--html".into()],
            &[],
            true,
            &mut Timing::default(),
            session.as_deref_mut(),
            &mut single,
        )?;
        let page = html::render(&rendered, &input, Path::new(source))?;
        fs::write(output, page).map_err(|e| e.to_string())?;
        if let Some(editor) = session {
            editor.done(None)?;
        }
        return Ok(());
    }
    let timed = args.first().is_some_and(|arg| arg == "--timings");
    let args = &args[usize::from(timed)..];
    let mapping = args.first().is_some_and(|arg| arg == "--map");
    let args = &args[usize::from(mapping)..];
    let flow = args.first().is_some_and(|arg| arg == "--flow");
    if timed && !flow {
        return Err("use --timings with --flow".into());
    }
    if mapping && !flow {
        return Err("use --map --flow to request source locations".into());
    }
    let extended = flow || args.first().is_some_and(|arg| arg == "--layout");
    let [source, output, symbols, paths @ ..] = &args[usize::from(extended)..] else {
        return Err(
            "usage: math_pdf --html SOURCE.yu OUTPUT.html\n       math_pdf [--layout] SOURCE.yu OUTPUT.pdf SYMBOLS FONT [FONT ...]\n       math_pdf [--session] [--timings] [--map] --flow SOURCE.yu OUTPUT.pdf SYMBOLS MATH_FONT BODY_FONT [--math FILE | --body FILE] ...".into(),
        );
    };
    let symbols = symbols.to_str().ok_or("expected UTF-8 symbols")?;
    if paths.is_empty() {
        return Err("expected a math font".into());
    }
    let mut math = vec![];
    let mut bodies = vec![];
    if flow {
        let [first, body, extra @ ..] = paths else {
            return Err("--flow expects a math font and a body font".into());
        };
        math.push(first);
        bodies.push(Path::new(body));
        let mut opts = extra.iter();
        while let Some(opt) = opts.next() {
            let path = opts.next().ok_or("missing font path")?;
            if opt == "--math" {
                math.push(path);
            } else if opt == "--body" {
                bodies.push(Path::new(path));
            } else {
                return Err(format!("unknown font option {opt:?}"));
            }
        }
    } else {
        if extended && paths.len() != 1 {
            return Err("--layout expects a single font".into());
        }
        math.extend(paths);
    }
    let mut timing = Timing::new(timed);
    let mut tables = Vec::new();
    let mut fonts = Vec::new();
    for path in math {
        let data: Data = fs::read(path).map_err(|e| format!("{path:?}: {e}"))?.into();
        let table = measure::table(data.as_ref(), symbols, extended)
            .map_err(|e| format!("{path:?}: {e}"))?;
        tables.push(table);
        fonts.push(Font::new(data, 0).ok_or("invalid font")?);
    }
    timing.end("math_fonts");
    let text = fs::read_to_string(source).map_err(|e| e.to_string())?;
    let mut args = vec![symbols.to_owned()];
    args.extend(tables.iter().flat_map(Table::values).map(|n| n.to_string()));
    if flow {
        args.insert(0, "--flow".to_owned());
    }
    timing.end("input");
    let bodies = bodies
        .into_iter()
        .map(|body| fs::read(body).map_err(|e| format!("{body:?}: {e}")))
        .collect::<Result<Vec<_>, _>>()?;
    let rendered = layout(
        Path::new(source),
        &text,
        &mut args,
        &bodies,
        flow,
        &mut timing,
        session.as_deref_mut(),
        &mut single,
    )?;
    timing.end("cleanup");
    let mut map = origins::Map {
        file: if mapping {
            source.to_str().ok_or("expected UTF-8 path")?
        } else {
            ""
        },
        entries: Vec::new(),
    };
    let (scene, pdf) = if flow {
        flow_pdf(
            rendered,
            &fonts,
            &tables,
            bodies,
            &text,
            mapping.then_some(&mut map.entries),
            &mut timing,
        )?
    } else {
        let scene = Scene::parse(&rendered.commands, &tables, 1_000_000)?;
        let pdf = paint(&scene, &fonts, &tables)?;
        (scene, pdf)
    };
    fs::write(output, pdf).map_err(|e| e.to_string())?;
    if let Some(editor) = session {
        editor.done(mapping.then_some(map))?;
    } else if mapping {
        serde_json::to_writer(std::io::stdout().lock(), &map).map_err(|e| e.to_string())?;
    }
    timing.report();
    eprintln!(
        "{} nodes, {} visible marks",
        scene.node_count(),
        scene.leaves
    );
    Ok(())
}
