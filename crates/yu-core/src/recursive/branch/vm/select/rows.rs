//! Recognize parallel Expr::Select initializers with the same ordered
//! guards. Decode only exact forward jumps to the next test and Return.
use super::*;

#[derive(Clone, PartialEq, Eq)]
pub(crate) struct Rows {
    pub(super) first: usize,
    width: usize,
    pub(super) tests: Box<[u32]>,
    values: Box<[Source]>,
}

impl Rows {
    pub(super) fn width(&self) -> usize {
        self.width
    }

    pub(super) fn read(
        image: &Image,
        steps: &[Step],
        private: &impl Fn(usize) -> bool,
    ) -> Option<Self> {
        let Step::Eval(first) = *steps.first()? else {
            return None;
        };
        let field = |to: usize| {
            let body = image.bodies.get(image.public().checked_add(to)?)?;
            body.entries[Base::Bool as usize].as_ref()?;
            Some(body.code)
        };
        let column = field(first)?;
        if column.len() < 10 || !(column.len() - 2).is_multiple_of(4) || steps.len() < 4 {
            return None;
        }
        let height = (column.len() - 2) / 4;
        let mut tests = Vec::with_capacity(height);
        for chunk in column.chunks_exact(4) {
            let I::Capture(i) = chunk[0] else { return None };
            // All guards stay in the unchanged prefix, even if the
            // selected values themselves read earlier outputs.
            if i >= first {
                return None;
            }
            tests.push(u32::try_from(i).ok()?);
        }
        let mut width = 0;
        for step in steps {
            let Step::Eval(to) = *step else { break };
            if to != first + width
                || !private(to)
                || !field(to).is_some_and(|code| matches_column(image, code, to, &tests))
            {
                break;
            }
            width += 1;
        }
        if width < 4 {
            return None;
        }
        // Store the leaves by arm so only the chosen row is visited.
        let mut values = Vec::with_capacity((height + 1) * width);
        for row in 0..=height {
            let at = row * 4 + if row == height { 0 } else { 2 };
            for to in first..first + width {
                values.push(leaf(image, &field(to)?[at], to, at)?);
            }
        }
        Some(Self {
            first,
            width,
            tests: tests.into(),
            values: values.into(),
        })
    }

    pub(super) fn execute(
        &self,
        image: &Image,
        cells: &mut [Slot],
        choices: &mut Choices,
    ) -> Option<usize> {
        let mut row = 0;
        for &i in &self.tests {
            if arm(Some(i), cells)? != 0 {
                break;
            }
            row += 1;
        }
        let end = self.first + self.width;
        let cells = cells.get_mut(..end)?;
        choices.before_writes(cells, self.first..end);
        let start = row * self.width;
        for (to, src) in (self.first..end).zip(&self.values[start..start + self.width]) {
            let (inputs, out) = cells.split_at_mut(to);
            out[0].copy_scalar(src.scalar(image, inputs)?);
        }
        Some(self.width)
    }
}

fn matches_column(image: &Image, code: &[I], to: usize, tests: &[u32]) -> bool {
    let end = tests.len() * 4;
    code.len() == end + 2
        && matches!(code[end + 1], I::Return)
        && leaf(image, &code[end], to, end).is_some()
        && tests.iter().enumerate().all(|(i, &test)| {
            let at = 4 * i;
            matches!(code[at], I::Capture(t) if t == test as usize)
                && matches!(code[at+1], I::JumpUnless(next) if next == at + 4)
                && matches!(code[at+3], I::Jump(done) if done == end+1)
                && leaf(image, &code[at + 2], to, at + 2).is_some()
        })
}

fn leaf(image: &Image, op: &I, to: usize, at: usize) -> Option<Source> {
    match op {
        I::Capture(i) if *i < to => Some(Source::Cell(u32::try_from(*i).ok()?)),
        I::Push(_) => Some(Source::Literal(
            image
                .bodies
                .position(image.public() + to, u32::try_from(at).ok()?)?,
        )),
        _ => None,
    }
}

#[cfg(test)]
mod tests;
