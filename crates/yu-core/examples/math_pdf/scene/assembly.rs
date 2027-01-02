//! TeX vertical recipes. Keep the measured OpenType construction as a
//! fallback until the document class and companion font are both known.
use super::{Cluster, Item, Mark, Node, Scene, Table};

pub(super) struct Request {
    pub node: usize,
    pub slot: usize,
    pub size: u16,
    pub design: u8,
    pub steps: u16,
    pub width: u32,
    pub up: i32,
}

#[derive(Clone, Copy)]
pub struct Stack {
    pub face: usize,
    pub width: u32,
    pub up: i32,
    // Nonzero glyph ids. A missing *required* glyph falls back as a unit.
    ends: [u16; 4],
    repeat: u16,
    cap: u8,
    radical: bool,
}

impl Request {
    fn resolve(
        &self,
        symbol: char,
        face: usize,
        glyph: impl Fn(u16) -> Option<u16>,
    ) -> Option<Stack> {
        let right = u16::from(matches!(symbol, ')' | ']' | '}' | '⌋' | '⌉'));
        let design = self.design;
        let rule = [49, 45, 42, 40][design as usize];
        let steps = self.steps;
        // TFM VARCHAR slots, in drawing order. Each step is 0.6 em.
        // A brace adds a 0.3 em extender on *both* sides of the cusp.
        let (base, cap, parts) = match symbol {
            '(' | ')' => (6, rule, [48 + right, 66 + right, 0, 64 + right]),
            '[' | ']' => (6, rule, [50 + right, 54 + right, 0, 52 + right]),
            '⌈' | '⌉' => (3, rule, [50 + right, 54 + right, 0, 0]),
            '⌊' | '⌋' => (3, rule, [0, 54 + right, 0, 52 + right]),
            '{' | '}' => (6, 0, [56 + right, 62, 60 + right, 58 + right]),
            '|' | '‖' => (0, 0, [0, if symbol == '|' { 12 } else { 13 }, 0, 0]),
            '√' if steps <= 5 => (steps, rule, [110 + steps, 0, 0, 0]),
            '√' => (4, rule, [118, 117, 0, 116]),
            _ => return None,
        };
        let repeat = steps.checked_sub(base)?;
        let mut ends = [0; 4];
        for (i, code) in parts.into_iter().enumerate() {
            if code != 0 && (i != 1 || repeat > 0) {
                ends[i] = glyph(128 * u16::from(3 - design) + code)?;
            }
        }
        Some(Stack {
            face,
            width: self.width,
            up: self.up,
            ends,
            repeat,
            cap,
            radical: symbol == '√',
        })
    }
}

impl Stack {
    /// Origins relative to the top of the stack in em. The radical's
    /// upper hook starts at the *bottom* of its horizontal rule.
    pub fn pieces(self) -> impl Iterator<Item = (u16, f32)> {
        let [top, ext, middle, bottom] = self.ends;
        let cap = f32::from(self.cap) / 1000.;
        let first = if top == 0 {
            0.
        } else if self.radical {
            0.6
        } else if middle != 0 {
            0.9
        } else {
            1.8
        };
        let step = if middle == 0 { 0.6 } else { 0.3 };
        let run = f32::from(self.repeat) * step;
        let second = first + run + 1.8;
        let last = if middle == 0 {
            first + run
        } else {
            second + run
        };
        let repeats =
            move |offset, count| (0..count).map(move |i| (ext, offset + f32::from(i) * step));
        (top != 0)
            .then_some((top, cap))
            .into_iter()
            .chain(repeats(first, self.repeat))
            .chain((middle != 0).then_some((middle, first + run)))
            .chain(repeats(second, if middle != 0 { self.repeat } else { 0 }))
            .chain((bottom != 0).then_some((bottom, last + if self.radical { 0. } else { cap })))
    }
}

impl Scene {
    pub(super) fn resolve_stacks(&mut self, tables: &[Table]) {
        let pending = std::mem::take(&mut self.stacks);
        let Some(font) = &self.optical else { return };
        for request in pending {
            let symbol = tables[0].glyphs[request.slot].symbol;
            let Some(stack) = request.resolve(symbol, font.face, |index| {
                font.extension(0, index).map(|(_, id)| id)
            }) else {
                continue;
            };
            // The expansion budget was already checked for both drawings.
            let Node { item, .. } = &mut self.nodes[request.node];
            *item = Item::Leaf(Mark::Glyph(
                0,
                request.slot,
                request.size,
                Cluster::Stack(stack),
            ));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Request;

    fn request(steps: u16) -> Request {
        Request {
            node: 1,
            slot: 0,
            size: 1000,
            design: 3,
            steps,
            width: 875,
            up: 2350,
        }
    }

    #[test]
    fn tfm_pieces_share_the_same_origin_as_a_42pt_stack_in_cmex10() {
        let parts = |c| {
            request(7)
                .resolve(c, 0, Some)
                .unwrap()
                .pieces()
                .map(|(g, y)| (g, (y * 1000.).round() as i32))
                .collect::<Vec<_>>()
        };
        assert_eq!(parts('('), [(48, 40), (66, 1800), (64, 2440)]);
        assert_eq!(parts(']'), [(51, 40), (55, 1800), (53, 2440)]);
        assert_eq!(
            parts('{'),
            [(56, 0), (62, 900), (60, 1200), (62, 3000), (58, 3300)]
        );
        assert_eq!(
            parts('⌈'),
            [(50, 40), (54, 1800), (54, 2400), (54, 3000), (54, 3600)]
        );
        assert_eq!(
            parts('⌋'),
            [(55, 0), (55, 600), (55, 1200), (55, 1800), (53, 2440)]
        );
        assert_eq!(
            parts('√'),
            [(118, 40), (117, 600), (117, 1200), (117, 1800), (116, 2400)]
        );
        assert_eq!(parts('‖').len(), 7);
        assert_eq!(parts('|')[6], (12, 3600));
    }

    #[test]
    fn each_root_design_meets_its_own_rule_and_missing_extenders_never_mix_fonts() {
        for (design, thickness) in [49, 45, 42, 40].into_iter().enumerate() {
            let mut r = request(2);
            r.design = design as u8;
            let (g, y) = r.resolve('√', 0, Some).unwrap().pieces().next().unwrap();
            assert_eq!(usize::from(g), 128 * (3 - design) + 112);
            assert_eq!((1000. * y).round() as i32, thickness);
        }
        let incomplete = |i| (i != 62).then_some(i);
        assert!(request(6).resolve('}', 0, incomplete).is_some());
        assert!(request(7).resolve('}', 0, incomplete).is_none());
        assert!(request(4).resolve('(', 0, Some).is_none());
    }
}
