//! In-process browser adapter. The compositor stays in a separate worker.
use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, ops::Range};
use wasm_bindgen::prelude::*;
use yumark_editor::{Area, Kind, Op, Page, Site, motion, project_with};

#[wasm_bindgen]
pub fn editor_version() -> u32 {
    yumark_editor::protocol::VERSION
}

#[wasm_bindgen]
extern "C" {
    pub type Ruler;
    #[wasm_bindgen(method)]
    fn advance(this: &Ruler, text: &str) -> f32;
}

#[derive(Deserialize)]
struct Entry {
    file: Option<String>,
    kind: Kind,
    source: Range<usize>,
    placement: Placement,
}

#[derive(Deserialize)]
struct Placement {
    page: usize,
    paragraph: usize,
    row: usize,
    left: f32,
    right: f32,
    top: f32,
    bottom: f32,
}

#[derive(Deserialize)]
struct Map {
    file: String,
    entries: Vec<Entry>,
}

/// Cache the visible viewport, never a whole manuscript project. Map indices
/// stay stable across hit testing and successive cursor moves.
#[wasm_bindgen]
pub struct Surface {
    file: String,
    entries: Vec<(Option<String>, usize, Site)>,
    navigation: Option<(Option<usize>, motion::Navigation)>,
    width: f32,
    height: f32,
}

#[derive(Deserialize)]
struct Edit {
    file: String,
    page: usize,
    last: usize,
    area: Area,
    head: usize,
    reveal: Option<Range<usize>>,
    neighbors: BTreeMap<String, String>,
}

#[derive(Serialize)]
struct Origin<'a> {
    file: &'a str,
    #[serde(flatten)]
    site: Site,
}

#[derive(Serialize)]
struct Patch<'a> {
    removed: Range<usize>,
    inserted: Range<usize>,
    sites: Vec<Origin<'a>>,
    ops: Vec<Op>,
}

#[wasm_bindgen]
impl Surface {
    #[wasm_bindgen(constructor)]
    pub fn new(map: &str, width: f32, height: f32) -> Result<Surface, String> {
        let Map { file, entries } = serde_json::from_str(map).map_err(|e| e.to_string())?;
        let entries = entries
            .into_iter()
            .map(|e| {
                let p = e.placement;
                (
                    e.file,
                    p.page,
                    Site {
                        range: e.source,
                        kind: e.kind,
                        paragraph: p.paragraph,
                        row: p.row,
                        left: p.left / width,
                        right: p.right / width,
                        top: p.top / height,
                        bottom: p.bottom / height,
                    },
                )
            })
            .collect();
        Ok(Self {
            file,
            entries,
            navigation: None,
            width,
            height,
        })
    }

    pub fn hit(&self, page: usize, x: f32, y: f32) -> Option<usize> {
        motion::hit_index(
            self.entries
                .iter()
                .enumerate()
                .filter_map(|(i, (_, p, site))| (*p == page).then_some((i, site))),
            x / self.width,
            y / self.height,
        )
    }

    /// pin encodes the last map index and edge in one small integer.
    pub fn step(
        &mut self,
        page: Option<usize>,
        file: &str,
        byte: usize,
        key: &str,
        pin: Option<usize>,
        aim: Option<f32>,
    ) -> Option<String> {
        if self
            .navigation
            .as_ref()
            .is_none_or(|(current, _)| *current != page)
        {
            let visible = self
                .entries
                .iter()
                .enumerate()
                .filter_map(|(i, (path, p, site))| {
                    page.is_none_or(|v| v == *p).then_some((
                        i,
                        path.as_deref().unwrap_or(&self.file),
                        *p,
                        site,
                    ))
                });
            self.navigation = Some((page, motion::Navigation::new(visible)));
        }
        let pin = pin.map(|i| (i / 2, i % 2 == 1));
        let step = self
            .navigation
            .as_ref()?
            .1
            .step(file, byte, key, pin, aim)?;
        serde_json::to_string(&step).ok()
    }

    /// Input offsets are UTF-8 throughout. No proposed text is retained here.
    pub fn project(
        &self,
        mut old: String,
        mut value: String,
        edit: &str,
        ruler: &Ruler,
    ) -> Option<String> {
        let edit: Edit = serde_json::from_str(edit).ok()?;
        if !value.is_char_boundary(edit.head)
            || edit.reveal.as_ref().is_some_and(|r| r.end > value.len())
        {
            return None;
        }
        // Give every visible chapter a disjoint byte interval. Only the
        // first buffer changes. A separator keeps its end caret distinct
        // from byte zero in a different file. Never send this scratch text
        // to the compiler or use it as a document.
        let mut before = BTreeMap::from([(edit.file.as_str(), 0..old.len())]);
        let mut after = vec![(edit.file.as_str(), 0..value.len())];
        for (path, text) in &edit.neighbors {
            old.push('\0');
            value.push('\0');
            let (a, b) = (old.len(), value.len());
            old.push_str(text);
            value.push_str(text);
            before.insert(path, a..old.len());
            after.push((path, b..value.len()));
        }
        let mut sites = vec![];
        for (path, p, site) in &self.entries {
            if *p != edit.page {
                continue;
            }
            let span = before.get(path.as_deref().unwrap_or(&self.file))?;
            if site.range.end > span.len() {
                return None;
            }
            sites.push(Site {
                range: span.start + site.range.start..span.start + site.range.end,
                ..site.clone()
            });
        }
        let page = Page {
            source: &old,
            sites: &sites,
            area: &edit.area,
            index: edit.page,
            final_step: edit.last,
            width_pt: self.width,
            height_pt: self.height,
        };
        let projection = project_with(&page, value, edit.head, edit.reveal, |g| {
            Some(ruler.advance(g))
        })?;
        let mut sites = Vec::with_capacity(projection.sites.len());
        for mut site in projection.sites {
            let i = after.partition_point(|(_, bytes)| bytes.end <= site.range.start);
            let (file, span) = after.get(i)?;
            if site.range.start < span.start || site.range.end > span.end {
                return None;
            }
            site.range = site.range.start - span.start..site.range.end - span.start;
            sites.push(Origin { file, site });
        }
        serde_json::to_string(&Patch {
            removed: projection.removed,
            inserted: projection.inserted,
            sites,
            ops: projection.ops,
        })
        .ok()
    }
}
