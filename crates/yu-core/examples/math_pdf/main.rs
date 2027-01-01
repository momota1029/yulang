//! Execute the Yulang program on every build, then paint its immutable boxes.
//! Usage: math_pdf [--session] --html SOURCE.yu OUTPUT.html
//!        math_pdf --html-series COUNT SOURCE.yu OUTPUT.html
//!        math_pdf --html-paper SOURCE.yu OUTPUT.json
//!        math_pdf --html-input SOURCE.yu INPUTS.json OUTPUT.html
//!        math_pdf [--layout] SOURCE.yu OUTPUT.pdf SYMBOLS FONT [FONT ...]
//!        math_pdf [--session] [--timings] [--map] --flow SOURCE.yu OUTPUT.pdf
//!        math_pdf [--session] [--timings] [--map] --flow SOURCE.yu OUTPUT.pdf SYMBOLS MATH_FONT BODY_FONT [--math FILE | --body FILE] ...
#[path = "../../native/allocator.rs"]
mod allocator;
mod bibliography;
#[cfg(test)]
mod comparison;
mod flow;
use flow::{Layout, flow_pdf};
mod fonts;
mod html;
#[cfg(test)]
mod latex;
mod measure;
mod origins;
mod outline;
mod painter;
mod panels;
#[cfg(not(target_family = "wasm"))]
mod raster;
mod scene;
mod session;
mod texts;
mod timing;
use texts::Texts;
use timing::Timing;

use krilla::{Data, page::PageSettings, text::Font};
use measure::Table;
use painter::Painter;
use scene::Scene;
use std::{env, fs, path::Path};
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{PrintInputs, Script},
};

// The proof sheet uses a single size. All positions are in thousandths of an em.
const SIZE: f32 = 36.;
const SCALE: f32 = SIZE / 1000.;

fn paint(scene: &Scene, fonts: &[Font], tables: &[Table]) -> Result<Vec<u8>, String> {
    let mut pdf = krilla::Document::new();
    let mut page =
        pdf.start_page_with(PageSettings::from_wh(419.53, 595.28).ok_or("page dimensions")?);
    let mut surface = page.surface();
    let painter = Painter {
        optical: None,
        #[cfg(not(target_family = "wasm"))]
        images: None,
        fonts,
        tables,
        texts: &Texts::default(),
        bodies: &[],
    };
    let mut invalid = false;
    scene.visit(|x, y, mark, ink| {
        let x = x as f32 * SCALE;
        let y = y as f32 * SCALE;
        invalid |= !painter.draw(&mut surface, x, y, SCALE, mark, ink.unwrap_or_default());
    });
    surface.finish();
    page.finish();
    if invalid {
        return Err("invalid line segment".into());
    }
    pdf.finish().map_err(|e| format!("PDF: {e:?}"))
}

fn layout<'a>(
    source: &Path,
    text: &str,
    args: &mut Vec<String>,
    metrics: &[i32],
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
        let message = e
            .yumark_body_message(true)
            .unwrap_or_else(|| format!("{:?}", e.cause));
        format!(
            "{}:{:?}: {message}",
            e.source.as_deref().unwrap_or(source).display(),
            e.range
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
    texts::reference_texts(
        std::iter::once(text).chain(script.render_sources().iter().map(|s| s.text())),
        &mut strings,
    );
    let texts = Texts::prepare_flow(bodies, args, strings, text);
    let mut commands = Vec::new();
    // Publication mode belongs to print_job, never to std::args.
    let program_args = match args.as_slice() {
        [mode, profile] if mode == "--html" && profile == "--paper" => &args[..1],
        other => other,
    };
    let (_, boxes) = script
        .run_with_print_inputs(
            &mut commands,
            65_536,
            program_args,
            |name| {
                let path = source.with_file_name(name);
                fs::read_to_string(&path)
                    .map(Into::into)
                    .map_err(|e| format!("resource {}: {e}", path.display()))
            },
            PrintInputs::Stream(args, metrics),
        )
        .map_err(|e| format!("run: {e:?}"))?;
    timing.end("execute");
    let output = flow::resolve(
        String::from_utf8(commands).map_err(|e| e.to_string())?,
        source,
        text,
        script.render_sources(),
    );
    timing.end("references");
    Ok(Layout {
        boxes,
        lines,
        commands: output?,
        texts,
        files: script.render_sources().to_vec(),
    })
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
    if let [mode, file, inputs, output] = args.as_slice()
        && mode == "--html-input"
    {
        return html::reader::publish(Path::new(file), Path::new(inputs), Path::new(output));
    }
    if let [mode, count, file, output] = args.as_slice()
        && mode == "--html-series"
    {
        return session::series(count, file, output);
    }
    build(&args, None)
}

fn build(
    args: &[std::ffi::OsString],
    mut session: Option<&mut session::Editor>,
) -> Result<(), String> {
    let mut samples = String::new();
    for pass in 0..3 {
        if let Some(next) = build_pass(args, session.as_deref_mut(), &samples, pass == 2)? {
            samples = next;
        } else {
            return Ok(());
        }
    }
    unreachable!()
}

fn build_pass(
    args: &[std::ffi::OsString],
    mut session: Option<&mut session::Editor>,
    samples: &str,
    last: bool,
) -> Result<Option<String>, String> {
    let mut single = None;
    if let [mode, source, output] = args
        && (mode == "--html" || mode == "--html-paper")
    {
        let input = fs::read_to_string(source).map_err(|e| e.to_string())?;
        let mut options = vec!["--html".into()];
        if mode == "--html-paper" {
            options.push("--paper".into());
        }
        let rendered = layout(
            Path::new(source),
            &input,
            &mut options,
            &[],
            &[],
            true,
            &mut Timing::default(),
            session.as_deref_mut(),
            &mut single,
        )?;
        let page = if mode == "--html-paper" {
            let paper = html::publication(&rendered, &input, Path::new(source))?;
            serde_json::to_string(&paper).map_err(|e| e.to_string())?
        } else {
            html::render(&rendered, &input, Path::new(source))?
        };
        fs::write(output, page).map_err(|e| e.to_string())?;
        if let Some(editor) = session {
            editor.done(None)?;
        }
        return Ok(None);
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
    let inputs = &args[usize::from(extended)..];
    let defaults;
    let inputs = if flow && inputs.len() == 2 {
        defaults = [
            inputs[0].clone(),
            inputs[1].clone(),
            fonts::SYMBOLS.into(),
            fonts::locate(fonts::MATH)?.into(),
            fonts::locate(fonts::BODY[0])?.into(),
            "--body".into(),
            fonts::locate(fonts::BODY[1])?.into(),
        ];
        &defaults[..]
    } else {
        inputs
    };
    let [source, output, symbols, paths @ ..] = inputs else {
        return Err(
            "usage: math_pdf --html SOURCE.yu OUTPUT.html\n       math_pdf [--layout] SOURCE.yu OUTPUT.pdf SYMBOLS FONT [FONT ...]\n       math_pdf [--session] [--timings] [--map] --flow SOURCE.yu OUTPUT.pdf [SYMBOLS MATH_FONT BODY_FONT [--math FILE | --body FILE] ...]".into(),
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
    let mut measured = None;
    let reuse = flow && math.len() == 1;
    for path in math {
        let data: Data = fs::read(path).map_err(|e| format!("{path:?}: {e}"))?.into();
        if reuse && let Some(editor) = session.as_deref_mut() {
            measured = Some(editor.math(path, data, symbols)?);
            break;
        }
        let mut table = measure::table(data.as_ref(), symbols, extended)
            .map_err(|e| format!("{path:?}: {e}"))?;
        if extended && let Some(bytes) = fonts::script(Path::new(path).parent()) {
            table.install_script(bytes);
        }
        tables.push(table);
        fonts.push(Font::new(data, 0).ok_or("invalid font")?);
    }
    let (tables, fonts) = match &measured {
        Some(m) => (
            std::slice::from_ref(&m.table),
            std::slice::from_ref(&m.font),
        ),
        None => (tables.as_slice(), fonts.as_slice()),
    };
    timing.end("math_fonts");
    let text = fs::read_to_string(source).map_err(|e| e.to_string())?;
    let mut args = vec![symbols.to_owned()];
    let metrics: Vec<_> = tables.iter().flat_map(Table::values).collect();
    if flow {
        args.insert(0, "--flow".to_owned());
        if !samples.is_empty() {
            args.splice(1..1, ["--mpages".into(), samples.to_owned()]);
        }
    }
    timing.end("input");
    let mut bodies = bodies
        .into_iter()
        .map(|body| fs::read(body).map_err(|e| format!("{body:?}: {e}")))
        .collect::<Result<Vec<_>, _>>()?;
    if flow {
        flow::for_formula_text(&mut bodies, &text);
    }
    let mut rendered = layout(
        Path::new(source),
        &text,
        &mut args,
        &metrics,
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
            &mut rendered,
            fonts,
            tables,
            bodies.into_iter().map(Data::from).collect(),
            flow::Document {
                path: Path::new(source),
                text: &text,
                output: Path::new(output),
            },
            mapping.then_some(&mut map.entries),
            &mut timing,
        )?
    } else {
        let scene = Scene::parse(&rendered.commands, tables, 1_000_000)?;
        let pdf = paint(&scene, fonts, tables)?;
        (scene, pdf)
    };
    if flow && !last && scene.math_samples != samples {
        return Ok(Some(scene.math_samples));
    }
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
    Ok(None)
}
