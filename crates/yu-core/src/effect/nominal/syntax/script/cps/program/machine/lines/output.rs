//! Lower only strict, side-effect-free integer-to-text maps. Each
//! successful item writes its chosen fragments directly to the private
//! block. A miss anywhere leaves the original map and its arguments live.
use super::*;

#[derive(Clone, Copy)]
pub(super) enum Piece {
    Text(usize),
    Integer(usize),
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(in super::super) fn map_text(
        &mut self,
        id: u32,
        up: &[V],
        sequence: Src,
        dst: usize,
        position: u32,
    ) -> Option<V> {
        if TRACE
            || self.debugging
            || !matches!(self.regs[self.base + position as usize], V::Small(0))
            || self.regs[dst].len().ok()? != 0
        {
            return None;
        }
        let xs = self.read(sequence).ok()?;
        let (input, len) = batch::Source::from(&xs)?;
        if !(32..=262_144).contains(&len) || !matches!(input.word(0), Some(Word::Int(_))) {
            return None;
        }
        let mut plan = lower::generating(self, id, up)?;
        let xs = V::generate_fields(len, |i, out| {
            let Word::Int(x) = input.word(i)? else {
                return None;
            };
            plan.words[0] = x;
            let selected = plan.evaluate("", &mut [])?;
            for piece in &plan.outputs[selected] {
                let mut digits = itoa::Buffer::new();
                let s = match *piece {
                    Piece::Integer(slot) => digits.format(plan.words[slot]),
                    Piece::Text(slot) => plan.texts[slot],
                };
                // Bound private storage, including maps of large literals.
                if s.len() > (8 << 20) - out.len() {
                    return None;
                }
                out.push_str(s);
            }
            Some(())
        })?;
        #[cfg(test)]
        {
            self.report.mapped += len;
        }
        Some(xs)
    }
}
