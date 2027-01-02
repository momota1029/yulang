//! Select the Computer Modern, AMS or Euler outline at the design size of a TeX atom.
//! The main MATH table continues to own layout, accents and stretch variants.
use super::{Face, Table, tex_metrics};

pub struct Designs {
    pub(in super::super) face: usize,
    magnification: f32,
    ids: Vec<[u16; 7]>,
    // CMEX10, 9, 8, 7 followed by the four wide accents of each
    // AMSb design (5, 7, 10). Older companions may lack the latter.
    extensions: Box<[u16; 512 + 12]>,
}

// Each family occupies 128 private slots per design. The AMS and Euler
// block follows the original CM and CMEX blocks so older font files
// still work. These addresses never enter source text or PDF ActualText.
fn address(slot: u32, design: usize) -> char {
    if slot >= 384 {
        // umsa.fd, umsb.fd and ueuf.fd select 5, 7 and 10 pt, even
        // when the TeX distribution has additional optical designs.
        let bank = [0, 1, 1, 2, 2, 2, 2][design];
        return char::from_u32(0xf1200 + 512 * bank + slot - 384).unwrap();
    }
    let design = if slot >= 256 { design.min(5) } else { design };
    char::from_u32(0xf0000 + design as u32 * 512 + slot).unwrap()
}

impl Designs {
    pub fn read(
        face: usize,
        bodies: &[impl AsRef<[u8]>],
        tables: &[Table],
        magnification: f32,
    ) -> Option<Self> {
        let table = tables.first()?;
        let tex = table.optical_directory?;
        let font = Face::parse(bodies.get(face)?.as_ref(), 0).ok()?;
        // Older bundles have the same symbol face without the math blocks.
        font.glyph_index(address(65, 5))?;
        // Only base and script glyphs with their own TFM metrics are eligible.
        // A bigger delimiter can carry the same Unicode character as its base.
        let count = table.extra[tex] as usize;
        let mut ids = vec![[0; 7]; count];
        for (i, designs) in ids.iter_mut().enumerate() {
            if table.extra[tex + 1 + i] <= 0 {
                continue;
            }
            if let Some(slot) = tex_metrics::optical_slot(table.glyphs[i].symbol) {
                *designs = std::array::from_fn(|d| {
                    font.glyph_index(address(slot, d)).map_or(0, |id| id.0)
                });
            }
        }
        Some(Self {
            face,
            magnification,
            ids,
            extensions: Box::new(std::array::from_fn(|i| {
                let code = if i < 512 {
                    char::from_u32(0xf1000 + i as u32).unwrap()
                } else {
                    let j = i - 512;
                    address(512 + 91 + (j % 4) as u32, [0, 2, 5][j / 4])
                };
                font.glyph_index(code).map_or(0, |id| id.0)
            })),
        })
    }

    pub fn extension(&self, family: usize, index: u16) -> Option<(usize, u16)> {
        let id = *self.extensions.get(usize::from(index))?;
        (family == 0 && id != 0).then_some((self.face, id))
    }

    pub fn glyph(&self, family: usize, slot: usize, size: f32) -> Option<(usize, u16)> {
        if family != 0 {
            return None;
        }
        let pt = size * (72.27 / 72.) / self.magnification;
        let design = [5.5, 6.5, 7.5, 8.5, 9.5, 11.5].partition_point(|&limit| pt >= limit);
        let id = self.ids.get(slot)?[design];
        (id != 0).then_some((self.face, id))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn optical_designs_follow_the_oml_and_oms_size_ranges() {
        let slot = |c| tex_metrics::optical_slot(c).unwrap();
        assert_eq!(slot('x'), 120);
        assert_eq!(slot('𝑥'), 128 + 120);
        assert_eq!(slot('→'), 256 + 33);
        assert_ne!(address(slot('𝑥'), 6), address(slot('𝑥'), 5));
        assert_eq!(address(slot('→'), 6), address(slot('→'), 5));
        assert_eq!(address(slot('⊞'), 0) as u32, 0xf1201);
        assert_eq!(address(slot('𝕂'), 1) as u32, 0xf1400 + 128 + 75);
        assert_eq!(address(slot('𝕂'), 2), address(slot('𝕂'), 1));
        assert_eq!(address(slot('𝔄'), 3) as u32, 0xf1600 + 256 + 65);
        assert_eq!(address(slot('𝔄'), 6), address(slot('𝔄'), 3));
        let faces = Designs {
            face: 3,
            magnification: 1.,
            ids: vec![[1, 2, 3, 4, 5, 6, 7], [0; 7]],
            extensions: Box::new([0; 512 + 12]),
        };
        let select = |pt: f32| faces.glyph(0, 0, pt * 72. / 72.27);
        assert_eq!(select(8.), Some((3, 4)));
        assert_eq!(select(10.95), Some((3, 6)));
        assert_eq!(select(12.), Some((3, 7)));
        assert_eq!(faces.glyph(0, 1, 12.), None);
        assert_eq!(faces.glyph(1, 0, 12.), None);
        assert_eq!(faces.extension(0, 90), None);
        assert_eq!(faces.extension(0, 512), None);

        let enlarged = Designs {
            magnification: 1.2,
            ..faces
        };
        for (size, expected) in [(12., 6), (8.4, 3), (6., 1)] {
            assert_eq!(
                enlarged.glyph(0, 0, size * 72. / 72.27),
                Some((3, expected))
            );
        }
    }

    #[test]
    #[ignore = "requires LM_MATH and TEX_SYMBOLS built with --math"]
    fn only_tex_glyphs_use_the_companion() {
        let read = |name| std::fs::read(std::env::var_os(name).unwrap()).unwrap();
        let table = super::super::table(&read("LM_MATH"), super::super::SYMBOLS, true).unwrap();
        let tables = [table];
        let original = tables[0].values().collect::<Vec<_>>();
        let font = read("TEX_SYMBOLS");
        let faces = Designs::read(0, &[&font], &tables, 1.).unwrap();
        let slot = |c| tables[0].glyphs.iter().position(|g| g.symbol == c).unwrap();
        for c in ['𝑥', 'A', '𝛽', '+', '=', '∈', '→', '('] {
            for size in [5., 6., 7., 8., 9., 10., 12.] {
                assert!(faces.glyph(0, slot(c), size).is_some(), "{c} {size}");
            }
        }
        assert_ne!(
            faces.glyph(0, slot('𝑥'), 12.),
            faces.glyph(0, slot('𝑥'), 10.)
        );
        let companion = Face::parse(&font, 0).unwrap();
        // Check each family independently against the file's actual cmap.
        // Old or partial bundles must fall back only for the missing designs.
        for (c, base) in [('⊞', 0xf1201), ('𝕂', 0xf12cb), ('𝔄', 0xf1341)] {
            for (pt, bank) in [(5., 0), (6., 1), (7., 1), (8., 2), (12., 2)] {
                let ch = char::from_u32(base + 512 * bank).unwrap();
                assert_eq!(
                    faces.glyph(0, slot(c), pt * 72. / 72.27),
                    companion.glyph_index(ch).map(|id| (0, id.0)),
                    "{c} {pt}"
                );
            }
        }
        let variant = tables[0]
            .glyphs
            .iter()
            .enumerate()
            .find(|(_, g)| g.symbol == '(' && g.id != tables[0].glyphs[slot('(')].id)
            .unwrap()
            .0;
        assert_eq!(faces.glyph(0, variant, 12.), None);
        let integral = faces
            .extension(0, 90)
            .expect("missing cmex10 display integral");
        assert_ne!(faces.extension(0, 82), Some(integral));
        assert_eq!(faces.extension(1, 90), None);
        for bank in 0..3 {
            for variant in 0..4 {
                let ch = char::from_u32(0xf12db + 512 * bank + variant).unwrap();
                let actual = faces.extension(0, (512 + 4 * bank + variant) as u16);
                assert_eq!(actual, companion.glyph_index(ch).map(|id| (0, id.0)));
            }
        }
        assert_eq!(faces.extension(0, 524), None);
        let cluster = super::super::super::scene::Cluster::Extension {
            index: 90,
            dx: -8,
            dy: -1024,
        };
        let (plain, chosen, origin) =
            cluster.resolve(Some(&faces), 0, slot('∫'), 1000, 0.125, [5., 170.]);
        assert_eq!(chosen, Some(integral));
        assert_eq!(plain.symbol('∫'), '∫');
        assert_eq!(origin, [4., 42.]);
        assert_eq!(original, tables[0].values().collect::<Vec<_>>());
    }
}
