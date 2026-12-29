//! Collect the measured slots and the paths needed to set new numbers.
//! The reader gets neither the source font files nor platform font lookup.
//! Unavailable shapes fail the whole edit before any DOM updates.
use super::{
    Formula, Renderer, Slots,
    glyphs::{Glyphs, Key, Positioned},
    paint,
};
use serde::{Deserialize, Serialize};
use std::{borrow::Cow, collections::BTreeMap};

#[derive(Serialize, Deserialize)]
pub(in super::super) struct Palette {
    args: Vec<String>,
    slots: Vec<Key>,
    runs: Vec<Vec<Positioned>>,
    outlines: BTreeMap<usize, BTreeMap<u16, (u16, String)>>,
}

#[cfg(not(target_arch = "wasm32"))]
pub(in super::super) fn prepare(cells: &[Formula<'_>]) -> Result<(Palette, Vec<String>), String> {
    use std::collections::BTreeSet;
    let renderer = Renderer::new(cells)?;
    let faces = super::Faces::new(&renderer);
    let mut needed = BTreeSet::new();
    let commands = Renderer::commands(cells, &renderer.args, &renderer.metrics, &renderer.bodies)?;
    let measured = (std::slice::from_ref(&renderer.table), Some(&renderer.texts));
    let images = paint(
        cells,
        &commands,
        &measured,
        &faces,
        |i| i,
        |image| needed.extend(image.used.keys().copied()),
    )?;
    // Include all optical sizes of digits, even those absent on the
    // initial page. A denominator may gain digits or become negative.
    let slots = renderer
        .table
        .glyphs
        .iter()
        .enumerate()
        .map(|(i, g)| {
            let key = faces.symbol(i);
            if g.symbol.is_ascii_digit() || "+−-.,%/=".contains(g.symbol) {
                needed.insert(key);
            }
            key
        })
        .collect();
    let runs = (0..renderer.texts.runs.len())
        .map(|i| faces.text(i).collect::<Vec<_>>())
        .collect::<Vec<_>>();
    needed.extend(runs.iter().flatten().map(|g| g.key));
    let mut outlines = BTreeMap::<usize, BTreeMap<_, _>>::new();
    for (face, id) in needed {
        if let Ok((em, path)) = faces.outline((face, id)) {
            outlines
                .entry(face)
                .or_default()
                .insert(id, (em, path.into_owned()));
        }
    }
    // The serialized palette still carries a complete string list. Older
    // readers and later edits use that exact sequence of arguments.
    let mut args = renderer.args;
    args.extend(renderer.metrics.iter().map(i32::to_string));
    Ok((
        Palette {
            args,
            slots,
            runs,
            outlines,
        },
        images,
    ))
}

impl Slots for Palette {
    fn measured(&self, face: usize, slot: usize) -> bool {
        face == 0 && slot < self.slots.len()
    }
    fn glyph_count(&self, i: usize) -> Option<usize> {
        self.runs.get(i).map(Vec::len)
    }
}

impl Glyphs for Palette {
    fn symbol(&self, index: usize) -> Key {
        self.slots[index]
    }
    fn text(&self, index: usize) -> impl Iterator<Item = Positioned> {
        self.runs[index].iter().copied()
    }
    fn outline(&self, (face, id): Key) -> Result<(u16, Cow<'_, str>), ()> {
        let (em, path) = self
            .outlines
            .get(&face)
            .and_then(|f| f.get(&id))
            .ok_or(())?;
        Ok((*em, Cow::Borrowed(path)))
    }
}

#[cfg(any(test, target_arch = "wasm32"))]
#[derive(Default)]
pub(in super::super) struct Last(Vec<Saved>);

#[cfg(any(test, target_arch = "wasm32"))]
struct Saved {
    content: String,
    display: bool,
    face: usize,
    points: u32,
    image: String,
}

#[cfg(any(test, target_arch = "wasm32"))]
impl Last {
    /// Keep at most one image per formula. Indices are positional, since
    /// links to paths are local to each formula even for identical content.
    pub(in super::super) fn update(
        &mut self,
        palette: &Palette,
        cells: &[Formula<'_>],
    ) -> Result<Vec<String>, String> {
        let mut indices = Vec::new();
        let mut changed = Vec::new();
        for (i, cell) in cells.iter().enumerate() {
            if self.0.get(i).is_some_and(|old| {
                old.content == cell.content
                    && old.display == cell.display
                    && old.face == cell.face
                    && old.points == cell.points
            }) {
                continue;
            }
            indices.push(i);
            changed.push(*cell);
        }
        if !changed.is_empty() {
            let commands = Renderer::layout(&changed, &palette.args, &[])?;
            let images = paint(
                &changed,
                &commands,
                palette,
                palette,
                |i| indices[i],
                |_| {},
            )?;
            for ((i, c), image) in indices.into_iter().zip(changed).zip(images) {
                let saved = Saved {
                    content: c.content.to_owned(),
                    display: c.display,
                    face: c.face,
                    points: c.points,
                    image,
                };
                if i == self.0.len() {
                    self.0.push(saved)
                } else {
                    self.0[i] = saved
                }
            }
        }
        self.0.truncate(cells.len());
        Ok(self.0.iter().map(|c| c.image.clone()).collect())
    }
}
