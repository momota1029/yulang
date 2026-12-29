//! A read-only traversal splits the input, recursively processes each
//! slice and consumes the results with a checked two-cursor loop.
use super::*;

mod lower_tree;

pub(super) struct Entry {
    id: u32,
    count_first: bool,
    tree: Option<Tree>,
}

struct Tree {
    stop: usize,
    divisor: usize,
    cut_cost: usize,
    child_cost: [usize; 2],
    finish_cost: usize,
    right_first: bool,
    right_input: bool,
    join: Plan,
}

impl Cache {
    pub(super) fn divide(
        &mut self,
        p: &Program,
        id: u32,
        count_first: bool,
        xs: &V,
        n: usize,
        fuel: usize,
    ) -> Option<V> {
        let entry = if let Some(item) = self
            .trees
            .iter()
            .find(|e| e.id == id && e.count_first == count_first)
        {
            item
        } else {
            if self.trees.len() == 8 {
                return None;
            }
            self.trees.push(Entry {
                id,
                count_first,
                tree: lower_tree::read(p, id, count_first),
            });
            self.trees.last()?
        };
        let tree = entry.tree.as_ref()?;
        if n < tree.stop || n > MAX_CELLS || xs.mobile() {
            return None;
        }
        let (source, len) = Source::from(xs)?;
        if len != n {
            return None;
        }
        let words = match source {
            Source::Words(v) => Cow::Borrowed(v),
            Source::Flat(..) | Source::Range(_) => {
                let mut data = Vec::with_capacity(n);
                for i in 0..n {
                    let Word::Int(x) = source.word(i)? else {
                        return None;
                    };
                    data.push(x);
                }
                Cow::Owned(data)
            }
            _ => return None,
        };
        let mut out = Vec::with_capacity(n);
        let mut work = Vec::with_capacity(n);
        tree.visit(
            &words,
            &mut out,
            &mut work,
            fuel,
            0,
            words::Choice::read(&tree.join),
        )?;
        Some(output(out))
    }
}

impl Tree {
    // Divide.agrees and Divide.fits. Each child appends no more than
    // its own input length. Siblings at all live levels cover disjoint
    // slices, so neither buffer needs to grow past the input length.
    fn visit(
        &self,
        xs: &[i64],
        out: &mut Vec<i64>,
        work: &mut Vec<i64>,
        fuel: usize,
        level: u32,
        choice: Option<words::Choice>,
    ) -> Option<()> {
        if xs.len() < self.stop {
            out.extend_from_slice(xs);
            return Some(());
        }
        // Bound host recursion independently of the Yuami budget.
        if level == 64 || self.cut_cost > fuel || self.finish_cost > fuel {
            return None;
        }
        let (left, right) = xs.split_at(xs.len() / self.divisor);
        let parts = [left, right];
        let first = usize::from(self.right_first);
        let start = work.len();
        self.visit(
            parts[first],
            work,
            out,
            fuel.checked_sub(self.child_cost[first])?,
            level + 1,
            choice,
        )?;
        let mid = work.len();
        self.visit(
            parts[1 - first],
            work,
            out,
            fuel.checked_sub(self.child_cost[1 - first])?,
            level + 1,
            choice,
        )?;
        // Divide.buffers. Only data above start belongs to this call.
        let (a, b) = work[start..].split_at(mid - start);
        let (x, y) = if self.right_first == self.right_input {
            (a, b)
        } else {
            (b, a)
        };
        if let Some(choice) = choice {
            choice.append(x, y, out);
        } else {
            self.join
                .append([Cursor::words(x), Cursor::words(y)], out)?;
        }
        work.truncate(start);
        Some(())
    }
}

#[cfg(test)]
mod tests;
