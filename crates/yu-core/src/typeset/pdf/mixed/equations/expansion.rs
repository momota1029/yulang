//! A formula stays one unit for line breaking and source mapping. For
//! optical adjustment only, it can supply its horizontal list of marks.
use super::super::{Page, runs::Content};
use super::{Object, Paragraph};
use std::{collections::BTreeMap, sync::Arc};

/// A mark in an inline object. Coordinates are in thousandths of the
/// surrounding em, measured from its baseline. Only a Roman glyph on the
/// main horizontal list supplies a character and a TFM advance.
#[derive(Clone, Copy, PartialEq)]
pub struct MathFragment {
    pub id: usize,
    pub x: u32,
    pub y: i32,
    pub roman: Option<(char, u32)>,
}

#[derive(Clone, Default, PartialEq)]
pub(in super::super) struct InlineInk(BTreeMap<(usize, Option<u32>), Formula>);

#[derive(Clone, PartialEq)]
pub(in super::super) struct Formula {
    pub width: u32,
    pieces: Arc<[MathFragment]>,
}

impl InlineInk {
    pub fn get(&self, id: usize, size: Option<f32>) -> Option<&Formula> {
        self.0.get(&(id, size.map(f32::to_bits)))
    }
}

impl Paragraph {
    /// Provide the font expansion of a horizontal list without adding any
    /// break opportunity. Omit a decomposition for linked or opaque boxes.
    pub fn prepare_math_expansion(
        &mut self,
        mut parts: impl FnMut(Object, Option<f32>) -> Vec<MathFragment>,
    ) {
        self.inline_ink.0.clear();
        for run in &self.runs {
            let Content::Object(obj) = run.content else {
                continue;
            };
            let key = (obj.id, run.size.map(f32::to_bits));
            if self.inline_ink.0.contains_key(&key) {
                continue;
            }
            let pieces = parts(obj, run.size);
            let mut width = 0;
            let mut edge = 0;
            for part in &pieces {
                let advance = part.roman.map_or(0, |(_, w)| w);
                if part.x < edge
                    || part.x > obj.width
                    || advance > obj.width - part.x
                    || (part.y != 0 && part.roman.is_some())
                {
                    width = 0;
                    break;
                }
                edge = part.x + advance;
                width += advance;
            }
            if width != 0 {
                self.inline_ink.0.insert(
                    key,
                    Formula {
                        width,
                        pieces: pieces.into(),
                    },
                );
            }
        }
    }
}

impl Formula {
    pub fn margins(&self, width: u32, bp: f64) -> [i16; 2] {
        let first = self
            .pieces
            .first()
            .filter(|v| v.x == 0)
            .and_then(|v| v.roman);
        let last = self
            .pieces
            .last()
            .and_then(|v| v.roman.filter(|(_, w)| v.x + *w == width));
        let margins = |(c, _)| super::super::latin::math_margins(c, bp);
        [
            first.map_or(0, |r| margins(r)[0]),
            last.map_or(0, |r| margins(r)[1]),
        ]
    }

    pub fn paint(&self, page: &mut dyn Page, x: f32, y: f32, size: f32, ink: [u8; 3], amount: i8) {
        let mut preceding = 0;
        for part in self.pieces.iter() {
            let dx = part.x as f32 + preceding as f32 * f32::from(amount) / 1000.;
            let left = x + dx * size / 1000.;
            if let Some((_, advance)) = part.roman {
                page.expanded_object(part.id, left, y, size, ink, amount);
                preceding += advance;
            } else {
                page.object(part.id, left, y + part.y as f32 * size / 1000., size, ink);
            }
        }
    }
}
