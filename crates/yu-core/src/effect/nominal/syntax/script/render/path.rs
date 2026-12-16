//! InlineTree.Code.splice_exact. For a one-token edit to a checked
//! scalar quotation, each sibling contributes one contiguous postorder
//! range. Check every range before emitting any code.
use super::*;

pub(super) struct Edit {
    site: Node,
    index: usize,
    leaf: Leaf,
}

pub(super) struct Path {
    count: usize,
    index: usize,
    leaf: Leaf,
}

pub(super) enum Visit<'a> {
    Step(InlineStep<'a, Leaf, Drawn>),
    Sibling(usize),
}

impl Cache {
    // Only called by the incremental checker for a top-level quote whose
    // unchanged embeddings are direct scalar names, with the same scope
    // and preceding declarations. A changed binding never takes this path.
    pub(in super::super) fn edit(&mut self, site: Node, index: usize, leaf: Leaf) {
        #[cfg(test)]
        if self.old.classic {
            return;
        }
        self.edit = Some(Edit { site, index, leaf });
    }

    pub(super) fn path(&self, d: &Driver<'_>, format: &Data, n: &Node) -> Option<Path> {
        let edit = self.edit.as_ref()?;
        if edit.site != *n {
            return None;
        }
        let old = self.old.runs.get(self.next.len())?;
        let Data::Record(Some(owner), _) = format else {
            return None;
        };
        if old.start != n.text_range().start() || old.owner != *owner || old.depth != d.depth {
            return None;
        }
        d.attached.closed_leaf(d.lib, owner, n)?;
        let count = old.code.len().div_ceil(2);
        let (mut first, mut len, mut k) = (0, count, edit.index);
        if k >= count {
            return None;
        }
        while len > 1 {
            let left = len / 2;
            let right = len - left;
            let split = first + 2 * left - 1;
            // A join is saved only if every descendant was saved.
            if k < left {
                old.code[first + 2 * len - 3].as_ref()?;
                len = left;
            } else {
                old.code[split - 1].as_ref()?;
                first = split;
                k -= left;
                len = right;
            }
        }
        let leaf = match &edit.leaf {
            Leaf::Text { value, span } => Leaf::Text {
                value: value.clone(),
                span: span.clone(),
            },
            Leaf::Embedded(node) => Leaf::Embedded(node.clone()),
        };
        Some(Path {
            count,
            index: edit.index,
            leaf,
        })
    }
}

impl Path {
    pub(super) fn len(&self) -> usize {
        self.count
    }

    pub(super) fn fold(&self, mut visit: impl FnMut(Visit<'_>) -> Check<Drawn>) -> Check<Drawn> {
        fn descend<'a>(
            len: usize,
            k: usize,
            leaf: &'a Leaf,
            visit: &mut impl FnMut(Visit<'a>) -> Check<Drawn>,
        ) -> Check<Drawn> {
            if len == 1 {
                return visit(Visit::Step(InlineStep::Leaf(leaf)));
            }
            let left = len / 2;
            let right = len - left;
            let (l, r) = if k < left {
                (
                    descend(left, k, leaf, visit)?,
                    visit(Visit::Sibling(right))?,
                )
            } else {
                (
                    visit(Visit::Sibling(left))?,
                    descend(right, k - left, leaf, visit)?,
                )
            };
            visit(Visit::Step(InlineStep::Join(l, r)))
        }
        descend(self.count, self.index, &self.leaf, &mut visit)
    }
}

impl Cursor<'_> {
    pub(super) fn sibling(&mut self, d: &mut Driver<'_>, leaves: usize) -> Drawn {
        let first = self.current.code.len();
        let end = first + 2 * leaves - 1;
        let old = self.previous.expect("prechecked path");
        let code = &old.code[first..end];
        let root = code.last().unwrap().as_ref().unwrap();
        let origin = d.cells.len();
        let width = root.width();
        let previous = old.ends[end - 1] - width;
        #[cfg(test)]
        let expand = self.expand;
        #[cfg(not(test))]
        let expand = false;
        if expand {
            for part in code {
                part.as_ref().expect("closed subtree").emit_cells(d);
            }
        } else {
            d.cells.share(previous, width, self.run, first..end);
            #[cfg(test)]
            let individual = self.individual;
            #[cfg(not(test))]
            let individual = false;
            if individual {
                d.steps.extend((origin..origin + width).map(Step::Eval));
            } else if width > 0 {
                d.steps.push(Step::EvalRange {
                    start: origin,
                    end: origin + width,
                });
            }
            d.publish.resize_with(origin + width, || Event::Private);
        }
        let value = root.result(origin);
        self.current
            .ends
            .extend(old.ends[first..end].iter().map(|i| origin + (i - previous)));
        self.current.code.extend_from_slice(code);
        self.reused.siblings += 1;
        self.reused.cells += d.cells.len() - origin;
        self.reused.leaves += leaves;
        self.reused.joins += leaves - 1;
        Drawn {
            value,
            origin,
            state: State::Hit,
        }
    }
}
