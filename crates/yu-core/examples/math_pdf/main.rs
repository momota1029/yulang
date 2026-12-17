//! Run a Yulang layout program once, then paint its immutable boxes.
//! Usage: math_pdf [--layout] SOURCE.yu OUTPUT.pdf SYMBOLS FONT [FONT ...]
mod measure;
mod scene;

use krilla::{
    Data,
    geom::{PathBuilder, Point},
    page::PageSettings,
    paint::{Fill, Stroke},
    text::{Font, GlyphId, KrillaGlyph},
};
use measure::Table;
use scene::{Mark, Scene};
use std::{env, fs, path::Path};
use yu_core::effect::nominal::syntax::{Prelude, script::Host};

// The proof sheet uses a single size. All positions are in thousandths of an em.
const SIZE: f32 = 36.;
const SCALE: f32 = SIZE / 1000.;

fn paint(scene: &Scene, fonts: &[Font], tables: &[Table]) -> Result<Vec<u8>, String> {
    let mut pdf = krilla::Document::new();
    let mut page =
        pdf.start_page_with(PageSettings::from_wh(419.53, 595.28).ok_or("page dimensions")?);
    let mut surface = page.surface();
    let mut invalid = false;
    scene.visit(|x, y, mark| {
        let x = x as f32 * SCALE;
        let y = y as f32 * SCALE;
        match mark {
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
                surface.set_fill(Some(Fill::default()));
                surface.draw_glyphs(
                    Point::from_xy(x, y),
                    &[glyph],
                    fonts[f].clone(),
                    text,
                    size as f32 * SCALE,
                    false,
                );
            }
            Mark::Stroke(dx, dy, width) => {
                surface.set_fill(None);
                surface.set_stroke(Some(Stroke {
                    width: width as f32 * SCALE,
                    ..Stroke::default()
                }));
                let mut path = PathBuilder::new();
                path.move_to(x, y);
                path.line_to(x + dx as f32 * SCALE, y + dy as f32 * SCALE);
                if let Some(path) = path.finish() {
                    surface.draw_path(&path);
                } else {
                    invalid = true;
                }
            }
        }
    });
    surface.finish();
    page.finish();
    if invalid {
        return Err("invalid line segment".into());
    }
    pdf.finish().map_err(|e| format!("PDF: {e:?}"))
}

fn layout(source: &Path, symbols: &str, tables: &[Table]) -> Result<Scene, String> {
    let text = fs::read_to_string(source).map_err(|e| e.to_string())?;
    let script = Prelude::standard()
        .map_err(|e| format!("prelude: {e:?}"))?
        .compile_at(text.into(), Some(source), false)
        .map_err(|e| {
            format!(
                "{}:{:?}: {:?}",
                e.source.as_deref().unwrap_or(Path::new(source)).display(),
                e.range,
                e.cause
            )
        })?;
    let mut args = vec![symbols.to_owned()];
    args.extend(tables.iter().flat_map(Table::values).map(|n| n.to_string()));
    let mut commands = Vec::new();
    script
        .run_with_args(&mut commands, 65_536, Host::Native, &args)
        .map_err(|e| format!("run: {e:?}"))?;
    Scene::parse(
        std::str::from_utf8(&commands).map_err(|e| e.to_string())?,
        tables,
        1_000_000,
    )
}

fn main() -> Result<(), String> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let extended = args.first().is_some_and(|arg| arg == "--layout");
    let [source, output, symbols, paths @ ..] = &args[usize::from(extended)..] else {
        return Err(
            "usage: math_pdf [--layout] SOURCE.yu OUTPUT.pdf SYMBOLS FONT [FONT ...]".into(),
        );
    };
    let symbols = symbols.to_str().ok_or("expected UTF-8 symbols")?;
    if paths.is_empty() {
        return Err("expected a math font".into());
    }
    if extended && paths.len() != 1 {
        return Err("--layout expects a single font".into());
    }
    let mut tables = Vec::new();
    let mut fonts = Vec::new();
    for path in paths {
        let data: Data = fs::read(path).map_err(|e| format!("{path:?}: {e}"))?.into();
        let table = measure::table(data.as_ref(), symbols, extended)
            .map_err(|e| format!("{path:?}: {e}"))?;
        tables.push(table);
        fonts.push(Font::new(data, 0).ok_or("invalid font")?);
    }
    let scene = layout(Path::new(source), symbols, &tables)?;
    let pdf = paint(&scene, &fonts, &tables)?;
    fs::write(output, pdf).map_err(|e| e.to_string())?;
    eprintln!(
        "{} nodes, {} visible marks",
        scene.node_count(),
        scene.leaves
    );
    Ok(())
}
