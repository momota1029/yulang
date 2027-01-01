//! Draw the immutable math boxes used by the PDF painter. No PDF conversion,
//! browser font dependency or second execution of the author's program.
mod glyphs;
pub(super) mod paper;
use super::super::{
    fonts,
    measure::{self, Table},
    outline::Path,
    scene::{Cluster, Mark, Scene, Slots},
    texts::Texts,
};
use glyphs::{Faces, Glyphs, Key};
use rustybuzz::ttf_parser::{Face, GlyphId};
use std::{
    collections::{BTreeSet, HashMap},
    fmt::Write,
    fs,
};
use yu_core::effect::nominal::syntax::{Prelude, script::Script};

#[derive(Clone, Copy)]
pub(super) struct Formula<'a> {
    pub content: &'a str,
    pub display: bool,
    pub face: usize,
    pub points: u32,
}

impl Formula<'_> {
    fn literals(&self) -> impl Iterator<Item = String> {
        self.content.split('<').filter_map(|part| {
            let (tag, text) = part.split_once('>')?;
            (tag == "mtext" || tag.starts_with("mo form=") || tag == super::BINARY_MODULUS).then(
                || {
                    text.replace("&lt;", "<")
                        .replace("&gt;", ">")
                        .replace("&amp;", "&")
                },
            )
        })
    }
}

struct Renderer {
    math: Vec<u8>,
    bodies: Vec<Result<Vec<u8>, String>>,
    table: Table,
    texts: Texts,
    args: Vec<String>,
    metrics: Vec<i32>,
}

impl Renderer {
    fn new(cells: &[Formula<'_>]) -> Result<Self, String> {
        let mut literals = BTreeSet::new();
        let mut symbols: BTreeSet<_> = fonts::SYMBOLS.chars().collect();
        for cell in cells {
            literals.extend(cell.literals());
            for word in cell.content.split('<') {
                if let Some(("mi" | "mn" | "mo", value)) = word.split_once('>') {
                    symbols.extend(value.chars());
                }
            }
        }
        let read = |name| fs::read(fonts::locate(name)?).map_err(|e| format!("{name}: {e}"));
        let math = read(fonts::MATH)?;
        let face = Face::parse(&math, 0).map_err(|e| e.to_string())?;
        let symbols: String = symbols
            .into_iter()
            .filter(|&c| {
                face.glyph_index(c)
                    .filter(|id| id.0 != 0)
                    .and_then(|id| face.glyph_bounding_box(id))
                    .is_some()
            })
            .collect();
        let mut table = measure::table(&math, &symbols, true)?;
        if let Some(bytes) = fonts::script(None) {
            table.install_script(bytes);
        }
        let mut args = vec!["--flow".into(), symbols];
        let metrics = table.values().collect();
        let bodies = if literals.is_empty() {
            Vec::new()
        } else {
            fonts::BODY.into_iter().map(read).collect()
        };
        // Keep the slot numbers even when only one body font is available.
        // Report a missing file only when that face is used by a literal.
        let files = bodies
            .iter()
            .map(|font| font.as_deref().unwrap_or_default());
        let texts = Texts::prepare(files, &mut args, literals);
        Ok(Self {
            math,
            bodies,
            table,
            texts,
            args,
            metrics,
        })
    }

    fn commands(
        cells: &[Formula<'_>],
        args: &[String],
        metrics: &[i32],
        bodies: &[Result<Vec<u8>, String>],
    ) -> Result<Vec<u8>, String> {
        for cell in cells {
            if cell.literals().next().is_some() {
                bodies
                    .get(cell.face)
                    .ok_or_else(|| format!("unknown body font {}", cell.face))?
                    .as_ref()
                    .map_err(Clone::clone)?;
            }
        }
        Self::layout(cells, args, metrics)
    }

    fn layout(cells: &[Formula<'_>], args: &[String], metrics: &[i32]) -> Result<Vec<u8>, String> {
        // Share the checked standard program between edits. Only a fixed
        // in-memory resource can be read, even for untrusted formula text.
        thread_local! {
            static CELLS: Result<Script, String> = Prelude::standard()
                .map_err(|e| format!("math prelude: {e:?}"))
                .and_then(|lib| lib.compile_script(include_str!("cells.yu").into())
                    .map_err(|e| format!("math renderer: {e:?}")));
        }
        let mut input = String::new();
        for cell in cells {
            if !input.is_empty() {
                input.push('\n');
            }
            if !cell.display {
                writeln!(input, "paragraph:0:{}:", cell.points).unwrap();
            }
            let kind = if cell.display { "display" } else { "inline" };
            write!(
                input,
                "{kind}:{}:{}:{}",
                cell.face, cell.points, cell.content
            )
            .unwrap();
        }
        let mut commands = Vec::new();
        CELLS.with(|checked| {
            let script = checked.as_ref().map_err(Clone::clone)?;
            script
                .run_preview_with_metrics(
                    &mut commands,
                    65_536,
                    args,
                    metrics,
                    |key| {
                        if key == "cells" {
                            Ok(input.as_str().into())
                        } else {
                            Err(format!("unexpected resource {key}"))
                        }
                    },
                    |_, _, _| {},
                )
                .map_err(|e| format!("{e:?}"))?;
            Ok::<_, String>(())
        })?;
        Ok(commands)
    }

    fn compose(&self, start: usize, cells: &[Formula<'_>]) -> Result<Vec<String>, String> {
        let commands = Self::commands(cells, &self.args, &self.metrics, &self.bodies)?;
        let tables = std::slice::from_ref(&self.table);
        paint(
            cells,
            &commands,
            &(tables, Some(&self.texts)),
            &Faces::new(self),
            |i| start + i,
            |_| {},
        )
    }
}

// The original formula index, including any unchanged cells, owns its
// local SVG ids. Filtering a batch must not renumber subsequent outlines.
fn paint(
    cells: &[Formula<'_>],
    commands: &[u8],
    slots: &impl Slots,
    faces: &impl Glyphs,
    index: impl Fn(usize) -> usize,
    mut painted: impl FnMut(&Image),
) -> Result<Vec<String>, String> {
    let mut objects = Vec::with_capacity(cells.len());
    let (scene, _, _) = Scene::flow_with_objects(
        std::str::from_utf8(commands).map_err(|e| e.to_string())?,
        slots,
        1_000_000,
        None,
        &[] as &[&[u8]],
        |object| objects.push(object),
    )?;
    if objects.len() != cells.len() {
        return Err("wrong number of SVG formulas".into());
    }
    let mut out = Vec::with_capacity(cells.len());
    for (object, cell) in objects.into_iter().zip(cells) {
        let mut image = Image {
            index: index(out.len()),
            ..Image::default()
        };
        scene.visit_box(object.id, |x, y, mark, ink| {
            if let Some([r, g, b]) = ink {
                write!(
                    image.marks,
                    "<g color='rgb({r},{g},{b})' fill='currentColor'>"
                )
                .unwrap();
            }
            let (x, y) = (x as f32, y as f32);
            match mark {
                Mark::Path(_) | Mark::Label(_) | Mark::Image(_) | Mark::Rectangle(..) => {
                    unreachable!("formula boxes have no drawings")
                }
                Mark::Glyph(_, _, size, Cluster::Brace(b)) => {
                    write!(image.marks, "<path fill='currentColor' transform='translate({x} {y})' d='{}'/>", b.path(size, [0; 3])).unwrap();
                }
                Mark::Glyph(_, _, _, cluster @ Cluster::Bars {height, weight, ..}) => {
                    let top = y-height as f32/2.;
                    for x in cluster.positions(x, 1.) {
                        write!(image.marks,"<path stroke='currentColor' stroke-width='{weight}' d='M{x} {top}v{height}'/>").unwrap();
                    }
                }
                Mark::Glyph(_, slot, size, cluster) => {
                    for x in cluster.positions(x, 1.) {
                        image.glyph(faces, faces.symbol(slot), size, x, y);
                    }
                }
                Mark::Text(i, size) => {
                    let mut pen = x;
                    for g in faces.text(i) {
                        let gx = pen + g.dx * f32::from(size);
                        let gy = y - g.dy * f32::from(size);
                        image.glyph(faces, g.key, size, gx, gy);
                        pen += g.advance * f32::from(size);
                    }
                }
                Mark::Stroke(dx, dy, w) => {
                    write!(
                        image.marks,
                        "<path stroke='currentColor' stroke-width='{w}' d='M{x} {y}l{dx} {dy}'/>"
                    )
                    .unwrap();
                }
            }
            if ink.is_some() {
                image.marks.push_str("</g>");
            }
        });
        painted(&image);
        let mut selected = super::selection::label(cell.content, object.up, object.down)?;
        selected.push_str(&image.finish(object.width, object.up, object.down)?);
        out.push(selected);
    }
    Ok(out)
}

#[derive(Default)]
struct Image {
    index: usize,
    used: HashMap<Key, u16>,
    defs: String,
    marks: String,
    missing: Option<u16>,
}
impl Image {
    fn glyph(&mut self, faces: &impl Glyphs, (slot, id): Key, size: u16, x: f32, y: f32) {
        let key = format!("yu-{}-{slot}-{id}", self.index);
        let em = match self.used.entry((slot, id)) {
            std::collections::hash_map::Entry::Occupied(e) => *e.get(),
            std::collections::hash_map::Entry::Vacant(e) => {
                let Ok((em, path)) = faces.outline((slot, id)) else {
                    self.missing = Some(id);
                    return;
                };
                if path.is_empty() {
                    return;
                }
                write!(self.defs, "<path id='{key}' d='{path}'/>").unwrap();
                e.insert(em);
                em
            }
        };
        let scale = f32::from(size) / f32::from(em);
        write!(
            self.marks,
            "<use href='#{key}' transform='translate({x} {y}) scale({scale} -{scale})'/>"
        )
        .unwrap();
    }

    fn finish(self, width: u32, up: u32, down: u32) -> Result<String, String> {
        if let Some(id) = self.missing {
            return Err(format!("missing outline for glyph {id}"));
        }
        let height = up.checked_add(down).ok_or("SVG height overflow")?;
        if width == 0 || (height == 0 && !self.marks.is_empty()) {
            return Err("empty SVG formula".into());
        }
        let em = |n| f64::from(n) / 1000.;
        if height == 0 {
            // A standalone mspace has an advance but no ink. A viewBox
            // with zero height would be invalid, so only size the viewport.
            return Ok(format!(
                "<svg aria-hidden='true' focusable='false' xmlns='http://www.w3.org/2000/svg' style='width:{}em;height:0'></svg>",
                em(width)
            ));
        }
        Ok(format!(
            "<svg aria-hidden='true' focusable='false' xmlns='http://www.w3.org/2000/svg' viewBox='0 -{up} {width} {height}' style='width:{}em;height:{}em;vertical-align:-{}em' fill='currentColor'><defs>{}</defs>{}</svg>",
            em(width),
            em(height),
            em(down),
            self.defs,
            self.marks
        ))
    }
}

// Retry the fixed, effect-free layout of the cells in smaller groups on
// failure. A missing symbol must not change the rest of the page.
pub fn images(cells: &[Formula<'_>]) -> Vec<Option<String>> {
    fn batch(renderer: &Renderer, cells: &[Formula<'_>], result: &mut Vec<Option<String>>) {
        match renderer.compose(result.len(), cells) {
            Ok(images) => result.extend(images.into_iter().map(Some)),
            Err(e) if cells.len() == 1 => {
                eprintln!(
                    "math_pdf: formula {} displayed as MathML: {e}",
                    result.len() + 1
                );
                result.push(None);
            }
            Err(_) => {
                let (left, right) = cells.split_at(cells.len() / 2);
                batch(renderer, left, result);
                batch(renderer, right, result);
            }
        }
    }
    if cells.is_empty() {
        return vec![];
    }
    let mut result = Vec::with_capacity(cells.len());
    match Renderer::new(cells) {
        Ok(renderer) => batch(&renderer, cells, &mut result),
        Err(e) => {
            eprintln!("math_pdf: displaying formulas as MathML: {e}");
            result.resize(cells.len(), None);
        }
    }
    result
}

#[test]
fn binary_modulus_is_measured_in_isolation_in_a_script() {
    let cell = Formula {
        content: concat!(
            "<mfrac><mrow><mi>x</mi>",
            "<mo lspace='0.277778em' rspace='0.277778em'>mod</mo>",
            "<mi>n</mi></mrow><mn>2</mn></mfrac>"
        ),
        display: false,
        face: 0,
        points: 11,
    };
    assert!(cell.literals().eq(["mod"]));
}

#[test]
fn fixed_program_keeps_each_formula_face_and_point_size() {
    // Inspect the template's style commands without requiring any host
    // fonts. HTML output skips glyph lookup but uses the same spans.
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(|| {
            let mut formulas = super::Formulas::default();
            let mut page = String::new();
            for (face, points, display, content) in [
                (1, 17, false, "<mtext>a:b</mtext>"),
                (0, 8, true, "<mi>x</mi>"),
            ] {
                formulas.face = face;
                formulas.points = points;
                formulas
                    .insert(&mut page, content, display, String::new(), false)
                    .unwrap();
            }
            let commands = Renderer::commands(
                &formulas.cells,
                &["--html".into()],
                &[],
                &[Ok(vec![]), Ok(vec![])],
            )
            .unwrap();
            let commands = String::from_utf8(commands).unwrap();
            assert!(
                commands.contains("style 1 17\ninline <mtext>a:b</mtext>"),
                "{commands}"
            );
            assert!(
                commands.contains("style 0 8\ndisplay <mi>x</mi>"),
                "{commands}"
            );
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn math_spaces_scale_with_script_style_and_keep_their_advance_without_ink() {
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(|| {
            // No glyphs or installed fonts. A single MATH header sets the
            // script scale to 70%, with zero extra space after a script.
            let mut metrics = [0; 34];
            metrics[6] = 700;
            metrics[18] = 34;
            metrics[19] = 34;
            let mut args = vec!["--flow".into(), String::new()];
            args.extend(metrics.map(|x| x.to_string()));
            let cells = [
                "<mspace width='1em'/>",
                "<mrow><mspace width='1em'/><mspace width='2em'/></mrow>",
                "<msup><mspace width='1em'/><mspace width='2em'/></msup>",
            ]
            .map(|content| Formula {
                content,
                display: false,
                face: 0,
                points: 12,
            });
            let commands = Renderer::commands(&cells, &args, &[], &[]).unwrap();
            assert_eq!(
                commands,
                Renderer::commands(&cells, &args[..2], &metrics, &[]).unwrap()
            );
            let mut objects = vec![];
            let (scene, _, _) = Scene::flow_with_objects(
                std::str::from_utf8(&commands).unwrap(),
                &(&[] as &[Table], Some(&Texts::default())),
                5,
                None,
                &[] as &[&[u8]],
                |object| objects.push(object),
            )
            .unwrap();
            assert_eq!(objects.len(), 3);
            for (object, width) in objects.into_iter().zip([1000, 3000, 2400]) {
                assert_eq!((object.width, object.up, object.down), (width, 0, 0));
                scene.visit_box(object.id, |_, _, _, _| panic!("space painted a mark"));
                let svg = Image::default()
                    .finish(object.width, object.up, object.down)
                    .unwrap();
                assert!(svg.contains(&format!("width:{}em;height:0", f64::from(width) / 1000.)));
                assert!(!svg.contains("viewBox"));
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn width_only_svg_requires_positive_advance_and_no_ink() {
    assert!(Image::default().finish(0, 0, 0).is_err());
    let ink = Image {
        marks: "<path/>".into(),
        ..Image::default()
    };
    assert!(ink.finish(1000, 0, 0).is_err());
}

#[test]
fn nested_highlights_restore_the_outer_weight_then_the_surrounding_math() {
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(|| {
            // Two slots for the ordinary and bold italic x. Inspect the
            // actual glyph selection, including the sibling after the box.
            let mut metrics = [0; 44];
            metrics[18] = 36;
            metrics[19] = 44;
            metrics[36..].copy_from_slice(&[400, 700, 0, 0, 500, 700, 0, 0]);
            let mut args = vec!["--flow".into(), "𝑥𝒙".into()];
            args.extend(metrics.map(|x| x.to_string()));
            let open = "<mpadded data-yu='2000 0 0 0 1 2 3 1'><mrow>";
            let close = "</mrow></mpadded>";
            let x = "<mi>x</mi>";
            let content = format!("<mrow>{x}{open}{x}{open}{x}{close}{x}{close}{x}</mrow>");
            let cell = Formula {
                content: &content,
                display: false,
                face: 0,
                points: 10,
            };
            let lines =
                String::from_utf8(Renderer::commands(&[cell], &args, &[], &[]).unwrap()).unwrap();
            let slots: Vec<_> = lines
                .lines()
                .filter_map(|s| s.strip_prefix("sized 0 "))
                .collect();
            assert_eq!(
                slots,
                ["0 1000", "1 1000", "1 1000", "1 1000", "0 1000"],
                "{lines}"
            );
        })
        .unwrap()
        .join()
        .unwrap();
}
