//! A second script alphabet, with its own advances and outlines. The primary
//! face still supplies the MATH constants, operators and all ordinary letters.
use super::{Face, Glyph, Table, thousandths};
use krilla::{Data, text::Font};

pub struct ScriptFace {
    pub data: Data,
    pub font: Font,
    start: usize,
}

impl Table {
    pub fn script_at(&self, index: usize) -> Option<&ScriptFace> {
        self.script.as_ref().filter(|face| index >= face.start)
    }

    /// Installation precedes serializing the layout arguments. The companion
    /// glyphs have no indices in the primary font's MATH anchor/kern tables.
    pub fn install_script(&mut self, bytes: Vec<u8>) -> bool {
        if self.script.is_some() || self.extra.is_empty() {
            return false;
        }
        let data: Data = bytes.into();
        let Some(font) = Font::new(data.clone(), 0) else {
            return false;
        };
        let Ok(face) = Face::parse(data.as_ref(), 0) else {
            return false;
        };
        if !face.names().into_iter().any(|n| {
            n.name_id == rustybuzz::ttf_parser::name_id::POST_SCRIPT_NAME
                && (if n.is_unicode() {
                    n.name
                        .iter()
                        .copied()
                        .eq(b"STIXTwoMath-Regular".iter().flat_map(|b| [0, *b]))
                } else {
                    n.name == b"STIXTwoMath-Regular"
                })
        }) {
            return false;
        }
        let em = i32::from(face.units_per_em());
        let scale = |v: i32| thousandths(v, em);
        let mut letters = Vec::with_capacity(26);
        for symbol in yu_core::typeset::alphabet::SCRIPT.chars() {
            let Some(id) = face.glyph_index(symbol).filter(|id| id.0 != 0) else {
                return false;
            };
            let Some(ink) = face.glyph_bounding_box(id) else {
                return false;
            };
            let Some(advance) = face.glyph_hor_advance(id) else {
                return false;
            };
            let edges = [scale(ink.y_max.into()), scale(ink.y_min.into())];
            letters.push(Glyph {
                symbol,
                id: id.0,
                advance: advance as f32 / em as f32,
                outline: false,
                dimensions: [
                    scale(advance.into()),
                    edges[0].max(0),
                    (-edges[1]).max(0),
                    0,
                ],
                ink: edges,
            });
        }
        let start = self.glyphs.len();
        let stacks = self.extra[self.extra.len() - 4] as usize - self.constants.len();
        self.extra[stacks - 1] = start as i32;
        self.extra[19 - self.constants.len()] += 4 * letters.len() as i32;
        self.glyphs.extend(letters);
        self.script = Some(ScriptFace { data, font, start });
        true
    }
}
