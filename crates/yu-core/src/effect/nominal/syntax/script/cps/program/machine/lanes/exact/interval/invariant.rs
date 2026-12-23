//! A range can prove the result of a selection if it is closed
//! under every step and the last row forces a unique answer.
use super::*;

impl Columns {
    /// RegisterCalls.final_invariant. Evaluate the original guards on
    /// every abstract step, including the one over all possible rows.
    pub(in super::super) fn invariant(
        &self,
        code: &Kernel,
        grid: &Grid,
        env: &[i64; real::SLOTS],
        word: i64,
    ) -> Option<i64> {
        let kind = code.nodes[0].kind;
        let output = code.outputs[0];
        if output != 0 && !matches!(code.nodes[output as usize].op, Expr::Choose(..)) {
            return None;
        }
        let initial = ValueRange::literal(kind, word)?;
        let apply = |state, rows| self.step(code, grid, env, Some(state), rows);
        let first = apply(initial, 0..grid.width)?;
        if output == 0 {
            // A silent check returns the unchanged, possibly signed seed.
            return Some(word);
        }
        if kind == Kind::Int {
            return None;
        }
        if first.unique() == Some(word) {
            return Some(word);
        }
        let enclosure = initial.join(first)?;
        if enclosure.contains(apply(enclosure, 0..grid.width)?)
            && let Some(word) = apply(enclosure, grid.width - 1..grid.width)?.unique()
        {
            return Some(word);
        }
        // RegisterCalls.invariant_segment. The first input provides
        // at most LIMIT boundaries. All other inputs are checked on
        // the exact same rows, even if their own boundaries differ.
        let xs = match &grid.cols {
            Axis::Values(xs) => xs,
            Axis::Range(_) => grid.columns.first()?,
        };
        let (offset, Summary::Exact(series)) = self.lookup(xs)? else {
            return None;
        };
        let mut start = 0;
        let mut state = initial;
        for piece in &series.0 {
            let end = piece.end.saturating_sub(offset).min(grid.width);
            if end <= start {
                continue;
            }
            state = apply(state, start..start + 1)?;
            if start + 1 < end && !state.contains(apply(state, start + 1..end)?) {
                return None;
            }
            if end == grid.width {
                return state.unique();
            }
            start = end;
        }
        None
    }
}

impl ValueRange {
    fn contains(self, part: Self) -> bool {
        match (self, part) {
            (Self::Number(x), Self::Number(y)) => x.span.0 <= y.span.0 && y.span.1 <= x.span.1,
            (Self::Truth(x), Self::Truth(y)) => x.is_none() || x == y,
            _ => false,
        }
    }

    fn unique(self) -> Option<i64> {
        match self {
            Self::Truth(Some(b)) => Some(i64::from(b)),
            Self::Number(r) => {
                let Span(x, y) = r.span;
                // An interval alone cannot determine the sign of zero.
                (x == y && x != 0.0).then_some(x.to_bits() as i64)
            }
            _ => None,
        }
    }

    // For a comparison selecting its own operands, both endpoints
    // of the numeric result are monotone in both arguments. The
    // ordinary union remains valid for all other conditionals.
    pub(super) fn refine(&mut self, test: Expr, arms: (Slot, Slot), yes: Self, no: Self) {
        let Expr::Binary(op @ (Arithmetic::Less | Arithmetic::Greater), x, y) = test else {
            return;
        };
        let (Self::Number(out), Self::Number(a), Self::Number(b)) = (self, yes, no) else {
            return;
        };
        let larger = if arms == (x, y) {
            op == Arithmetic::Greater
        } else if arms == (y, x) {
            op == Arithmetic::Less
        } else {
            return;
        };
        let pick = if larger { f64::max } else { f64::min };
        out.span = Span(pick(a.span.0, b.span.0), pick(a.span.1, b.span.1));
    }
}
