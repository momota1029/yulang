//! Opt-in measurements for the native --measure-layout command. Records
//! contain actual shaped clusters and object extents, never PDF operators.
//! No measurements are collected by ordinary editor or print sessions.
use super::{Content, Geometry, Paragraph, Row, Shaper, book::Book, runs::Shaped};
use serde_json::{Value, json};
use std::cell::RefCell;

thread_local! {
    static REFERENCES: RefCell<Option<Value>> = const {RefCell::new(None)};
    static REPORT: RefCell<Option<Value>> = const {RefCell::new(None)};
}

pub fn capture<E>(run: impl FnOnce() -> Result<(), E>) -> Result<Value, E> {
    let old = REPORT.replace(Some(Value::Null));
    let result = run();
    let measured = REPORT.replace(old);
    result.map(|_| measured.unwrap_or_default())
}

/// Collect destinations from the final pass only. Unlike glyph-level
/// measurement this stays small for books with hundreds of pages.
pub fn capture_references<E>(run: impl FnOnce() -> Result<(), E>) -> Result<Value, E> {
    let old = REFERENCES.replace(Some(Value::Null));
    let result = run();
    let index = REFERENCES.replace(old);
    result.map(|_| index.unwrap_or_default())
}

pub(super) fn references(labels: &dyn super::Labels, page: impl Fn(usize) -> Option<String>) {
    REFERENCES.with(|slot| {
        let mut guard = slot.borrow_mut();
        let Some(index) = guard.as_mut() else {
            return;
        };
        let mut rows = serde_json::Map::new();
        let mut remaining = 4usize << 20;
        labels.visit_labels(&mut |key, number, paragraph| {
            let Some(charge) = key
                .len()
                .checked_add(number.len())
                .and_then(|n| n.checked_add(48))
            else {
                return;
            };
            if charge <= remaining
                && let Some(folio) = page(paragraph)
            {
                remaining -= charge;
                rows.insert(key.to_owned(), json!({"number":number,"page":folio}));
            }
        });
        *index = json!({"version":1,"labels":rows});
    });
}

#[cfg(test)]
mod reference_tests {
    use super::*;
    struct Index;
    impl super::super::Labels for Index {
        fn lookup_label(&self, _: &str) -> Result<(&str, usize), String> {
            unreachable!()
        }
        fn visit_labels(&self, visit: &mut dyn FnMut(&str, &str, usize)) {
            visit("intro", "I", 0);
            visit("thm_a", "A.2", 1);
            visit("absent", "x", 2);
        }
    }
    #[test]
    fn index_uses_final_folios_without_retaining_a_failed_or_prior_layout() {
        let report = capture_references(|| {
            references(&Index, |_| Some("stale".into()));
            references(&Index, |i| ["iv", "3"].get(i).map(|s| s.to_string()));
            Ok::<_, ()>(())
        })
        .unwrap();
        assert_eq!(
            report,
            json!({"version":1,"labels":{
                "intro":{"number":"I","page":"iv"},
                "thm_a":{"number":"A.2","page":"3"}
            }})
        );
        assert!(
            capture_references(|| {
                references(&Index, |_| Some("old".into()));
                Err(())
            })
            .is_err()
        );
        assert_eq!(capture_references(|| Ok::<_, ()>(())).unwrap(), Value::Null);
    }
}

fn pt(v: f32) -> i32 {
    (v * 1000.).round() as i32
}

/// Exact measurement in millipoints, in flow order. Glyph indices are
/// local to a paragraph even when that paragraph crosses a page boundary.
#[allow(clippy::too_many_arguments)]
pub(super) fn observe(
    book: &Book,
    ps: &[Paragraph],
    rows: &[Row],
    pages: &[u32],
    shaped: &[Shaped],
    shapers: &mut [Shaper<'_, '_>],
    geo: &Geometry<'_>,
    guided: bool,
) {
    if REPORT.with(|s| s.borrow().is_none()) {
        return;
    }
    let mut lines = Vec::new();
    let mut offset = 0;
    let mut count = 0;
    for (page, &length) in pages.iter().enumerate() {
        for r in &rows[offset..offset + length as usize] {
            let p = &ps[r.paragraph];
            let runs = &shaped[r.paragraph];
            let g = &runs.glyphs;
            count += r.glyphs.len();
            if count > 300_000 {
                return;
            }
            let left = r.area.map_or_else(
                || {
                    book.left(page)
                        + ps[r.paragraph].composition.pane_left()
                        + if r.right {
                            book.columns
                                .map_or(0., |c| (book.width() as f32 + c.gutter) * 0.5)
                        } else {
                            0.
                        }
                },
                |pos| pos.0,
            );
            let y = if r.area.is_some() {
                0.
            } else {
                book.settings.margin_y
            } + r.baseline as f32 / 1000.;
            let x = |i: usize| {
                left + ((g.position(i) - g.position(r.glyphs.start)) as f32 + r.inset) * geo.scale
            };
            let mut glyphs = Vec::with_capacity(r.glyphs.len());
            for i in r.glyphs.clone() {
                let run = p.runs[runs.owners[i]];
                let val = &g.items[i];
                let size = run.size.unwrap_or(book.settings.size);
                let pos = x(i);
                let ch = &p.text[val.text_range.clone()];
                let (kind, advance, up, down) = match run.content {
                    Content::Object(obj) => (
                        "math",
                        obj.width as f32 * size * 0.001,
                        obj.up as f32 * size * 0.001,
                        obj.down as f32 * size * 0.001,
                    ),
                    Content::Grid => ("grid", x(i + 1) - pos, 0., 0.),
                    Content::Page(_) => ("page", x(i + 1) - pos, 0., 0.),
                    Content::Glue(_) => ("glue", x(i + 1) - pos, 0., 0.),
                    Content::Text => {
                        let font = &shapers[run.face].face;
                        let id = rustybuzz::ttf_parser::GlyphId(val.glyph_id.to_u32() as u16);
                        let advance = font.glyph_hor_advance(id).unwrap_or_default() as f32 * size
                            / font.units_per_em() as f32;
                        let (up, down) = shapers[run.face].ink(val, size);
                        ("text", advance, up as f32 * 0.001, down as f32 * 0.001)
                    }
                };
                glyphs.push(json!([
                    ch,
                    kind,
                    pt(pos),
                    pt(advance),
                    pt(size),
                    pt(up),
                    pt(down),
                    pt(val.x_offset * size),
                    run.face
                ]));
            }
            let role = p.composition.name();
            let table = r.table.as_deref().map(|t| {
                json!({"start":!t.continuation,"offset":t.offset,
                "rules":t.rules.map(|(a,b)|[pt(a),pt(b)])})
            });
            lines.push(json!({"slide":p.slide_info(),"table":table,"p":r.paragraph,"page":page,"bottom":p.bottom_at.is_some(),"role":role,"a":r.glyphs.start,"b":r.glyphs.end,"glyphs":glyphs,
                "y":pt(y),"up":r.up,"down":r.down,"x":pt(x(r.glyphs.start)),"end":pt(x(r.glyphs.end)),"label":p.end_label}));
        }
        offset += length as usize;
    }
    let signature = super::japanese::guide::signature(book, ps, shaped, rows, pages);
    let steps = super::slide_pages(ps)
        .into_iter()
        .map(|r| r.len())
        .collect::<Vec<_>>();
    REPORT.set(Some(json!({"steps":steps,"key":signature,"guided":guided,"movable":super::japanese::guide::movable(book,ps),"top":pt(book.settings.margin_y),"left":pt(book.settings.margin_x),"measure":pt(book.width()as f32),"depth":pt(book.height()as f32),"em":pt(book.settings.size),"width":pt(book.settings.width),"height":pt(book.settings.height),"pages":pages.len(),"lines":lines})));
}
