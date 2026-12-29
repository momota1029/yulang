//! The companion face supplies script capitals and Times-style letters
//! for imported newtxmath slides. The primary face owns the MATH constants.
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
        let mut letters = Vec::with_capacity(26 * 4);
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
        // Keep the native STIX advances first. TeX manuscripts use the
        // same outlines with the three RSFS optical designs from ursfs.fd.
        // The primary font's script letters model \mathcal, not \mathscr.
        for design in super::tex_metrics::SCRIPT {
            for (i, dimensions) in design.into_iter().enumerate() {
                letters.push(Glyph {
                    dimensions,
                    ..letters[i]
                });
            }
        }
        let start = self.glyphs.len();
        let stacks = self.extra[self.extra.len() - 4] as usize - self.constants.len();
        self.extra[stacks - 1] = start as i32;
        // Iterate the primary symbols, excluding constructed and ssty
        // glyphs. Both directories use offsets relative to the table.
        let tex = self.extra[self.extra.len() - 5] as usize - self.constants.len();
        let count = (tex - stacks - 6) / 2;
        for (i, g) in self.glyphs[..count].iter().enumerate() {
            let entry = self.extra[tex + 1 + i];
            let Some(records) = super::newtx::dimensions(g.symbol).filter(|_| entry > 0) else {
                continue;
            };
            let Some(id) = face.glyph_index(g.symbol).filter(|id| id.0 != 0) else {
                continue;
            };
            let (Some(ink), Some(advance)) =
                (face.glyph_bounding_box(id), face.glyph_hor_advance(id))
            else {
                continue;
            };
            let bank = entry as usize - self.constants.len();
            self.extra[bank - 1] = (start + letters.len()) as i32;
            for dimensions in records {
                letters.push(Glyph {
                    symbol: g.symbol,
                    id: id.0,
                    advance: advance as f32 / em as f32,
                    outline: false,
                    dimensions: dimensions.map(|v| v.max(0)),
                    ink: [scale(ink.y_max.into()), scale(ink.y_min.into())],
                });
            }
        }
        self.extra[19 - self.constants.len()] += 4 * letters.len() as i32;
        self.glyphs.extend(letters);
        self.script = Some(ScriptFace { data, font, start });
        true
    }
}

#[test]
#[ignore = "requires LM_MATH and STIX_MATH"]
fn companion_designs_use_their_own_slots_and_preserve_the_primary_metrics() {
    let read = |name| std::fs::read(std::env::var_os(name).unwrap()).unwrap();
    let mut table = super::table(&read("LM_MATH"), super::SYMBOLS, true).unwrap();
    let primary = table.glyphs.len();
    let original = table.values().collect::<Vec<_>>();
    let tex = original[original[18] as usize - 5] as usize;
    let x = table.glyphs.iter().position(|g| g.symbol == '𝑥').unwrap();
    let bank = original[tex + 1 + x] as usize;
    assert_eq!(original[bank - 1], -1);
    assert!(!table.install_script(read("LM_MATH")));
    assert_eq!(table.glyphs.len(), primary);
    assert!(table.install_script(read("STIX_MATH")));
    let values = table.values().collect::<Vec<_>>();
    assert_eq!(values[19] as usize, values.len());
    assert_eq!(values[bank..bank + 31], original[bank..bank + 31]);
    let first = values[bank - 1] as usize;
    assert!(first >= primary + 26 * 4);
    for (i, correction) in [229, 211, 188].into_iter().enumerate() {
        let a = table.glyphs[primary + 26 * (i + 1)];
        assert_eq!(a.symbol, '𝒜');
        assert_eq!(a.id, table.glyphs[primary].id);
        assert_eq!(a.dimensions[3], correction);
    }
    let x = table.glyphs[..primary]
        .iter()
        .position(|g| g.symbol == '𝔛')
        .unwrap();
    let bank = values[tex + 1 + x] as usize;
    assert_eq!(values[bank + 3 + 5 * 4], 719);
    assert!(table.script_at(x).is_none());
    assert!(table.script_at(first).is_some());
    for (i, width) in [492, 618, 693].into_iter().enumerate() {
        assert_eq!(table.glyphs[first + i].symbol, '𝑥');
        assert_eq!(table.glyphs[first + i].dimensions[0], width);
    }
}
