//! Recognize an ordinary list.fold whose item is an index into frozen
//! columns. The producer need not be adjacent. At runtime only an actual
//! selection of exactly the loop length enables this reduction.
use super::*;
use lists::Op as L;

impl Check<'_> {
    pub(in super::super) fn indexed(
        &self,
        mut steps: &[Step],
        item: usize,
        indices: usize,
        index: usize,
        bound: Bound,
        next: usize,
    ) -> Option<Filtered> {
        if !self.typed(item, Base::Int) || !self.typed(indices, Base::Int) {
            return None;
        }
        let mut scratch = Scratch {
            check: self,
            last: item,
            next,
        };
        let mut row = SmallVec::<[(usize, usize); 3]>::new();
        while let [Step::List(_), ..] | [Step::Eval(_), Step::List(_), ..] = steps {
            let key = if let [Step::Eval(copy), rest @ ..] = steps {
                if !matches!(self.code(*copy)?,[I::Capture(i),I::Return] if *i==item) {
                    return None;
                }
                let id = scratch.eval(&steps[0])?;
                steps = rest;
                id
            } else {
                item
            };
            let [Step::List(read), rest @ ..] = steps else {
                return None;
            };
            let L::Read(column, k) = read.op else {
                return None;
            };
            if read.cast.is_some() || key != k || column >= index || column == indices {
                return None;
            }
            row.push((scratch.fresh(read.to)?, column));
            steps = rest;
        }
        if row.is_empty() {
            return None;
        }
        // A tuple is copied in full before the first state write.
        let width = steps
            .iter()
            .rev()
            .take_while(|s| matches!(s, Step::Set { .. }))
            .count();
        if width == 0 {
            return None;
        }
        let tail = if width == 1 { 1 } else { 2 * width };
        let (mut actions, commit) = steps.split_at(steps.len().checked_sub(tail)?);
        let mut updates = Vec::with_capacity(width);
        let mut results = Vec::with_capacity(width);
        for _ in 0..width {
            let n=actions.iter().position(|s|matches!(s,Step::Eval(i)
                if matches!(self.code(*i),Some([I::Capture(a), .., I::Op(_),I::Return]) if *a<index)))?;
            let (expr, rest) = actions.split_at(n + 1);
            let (u, result) = scratch.update(expr, &row, index, bound)?;
            if u.state == indices {
                return None;
            }
            updates.push(u);
            results.push(result);
            actions = rest;
        }
        if !actions.is_empty() || !independent(&updates, &row) {
            return None;
        }
        scratch.commit(commit.iter(), &updates, &mut results)?;
        Some(Filtered {
            columns: row.iter().map(|&(_, xs)| xs).collect(),
            guard: None,
            updates: updates.into_boxed_slice(),
        })
    }
}
