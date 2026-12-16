//! Lower in the ordinary postorder. Cache only the append IR of a
//! closed string renderer. The VM still evaluates every instruction.
use super::super::yumark::{self, InlineStep, Leaf};
use super::*;

mod cells;
pub(super) use cells::Cells;
mod fragment;
mod path;
use fragment::Fragment;
use path::Visit;

#[derive(Default)]
pub(super) struct Cache {
    edit: Option<path::Edit>,
    old: Saved,
    next: Vec<Run>,
    reused: Reused,
}

#[derive(Default)]
struct Reused {
    leaves: usize,
    joins: usize,
    cells: usize,
    siblings: usize,
}

#[derive(Default, Clone)]
pub(super) struct Saved {
    runs: Rc<Vec<Run>>,
    #[cfg(test)]
    pub classic: bool,
    #[cfg(test)]
    pub expand: bool,
    #[cfg(test)]
    pub individual: bool,
}

struct Run {
    start: rowan::TextSize,
    owner: String,
    depth: usize,
    code: Vec<Option<Rc<Fragment>>>,
    // Absolute end slot of each postorder operation in this revision.
    ends: Vec<usize>,
}

impl Cache {
    pub(super) fn new(old: Option<&Saved>) -> Self {
        Self {
            old: old.cloned().unwrap_or_default(),
            ..Self::default()
        }
    }

    pub(super) fn recorded(&self) -> bool {
        #[cfg(test)]
        if self.old.classic {
            return false;
        }
        !self.next.is_empty()
    }

    pub(super) fn finish(self, stats: &mut InferenceStats) -> Saved {
        stats.render_siblings = self.reused.siblings;
        stats.reused_render_leaves = self.reused.leaves;
        stats.reused_render_joins = self.reused.joins;
        stats.reused_render_cells = self.reused.cells;
        Saved {
            runs: Rc::new(self.next),
            #[cfg(test)]
            classic: false,
            #[cfg(test)]
            expand: false,
            #[cfg(test)]
            individual: false,
        }
    }

    fn start(
        &mut self,
        d: &Driver<'_>,
        format: &Data,
        site: &Node,
        count: usize,
        prechecked: bool,
    ) -> Option<Cursor<'_>> {
        let Data::Record(Some(owner), _) = format else {
            return None;
        };
        // The path preflight checks this before choosing to skip the scan.
        if !prechecked {
            d.attached.closed_leaf(d.lib, owner, site)?;
        }
        let size = count * 2 - 1;
        let previous =
            self.old.runs.get(self.next.len()).filter(|run| {
                run.owner == *owner && run.depth == d.depth && run.code.len() == size
            });
        let run = self.next.len();
        self.next.push(Run {
            start: site.text_range().start(),
            owner: owner.clone(),
            depth: d.depth,
            code: Vec::with_capacity(size),
            ends: Vec::with_capacity(size),
        });
        Some(Cursor {
            run,
            #[cfg(test)]
            expand: self.old.expand,
            #[cfg(test)]
            individual: self.old.individual,
            previous,
            current: self.next.last_mut()?,
            joins: d.attached.closed_join(d.lib, owner).is_some(),
            reused: &mut self.reused,
        })
    }
}

struct Cursor<'a> {
    run: usize,
    #[cfg(test)]
    expand: bool,
    #[cfg(test)]
    individual: bool,
    previous: Option<&'a Run>,
    current: &'a mut Run,
    joins: bool,
    reused: &'a mut Reused,
}

// An uncached child makes the entire enclosing join ineligible.
// A regenerated child may feed a saved parent in the *next* revision.
#[derive(Clone, Copy, PartialEq)]
enum State {
    Dynamic,
    Fresh,
    Hit,
}

enum Inputs {
    One(Data),
    Pair(Data, Data),
}

struct Drawn {
    value: Data,
    origin: usize,
    state: State,
}

impl Cursor<'_> {
    fn replay(
        &mut self,
        d: &mut Driver<'_>,
        origin: usize,
        input: &Option<Arc<str>>,
    ) -> Option<Data> {
        // Equal leaf counts give identical postorder positions. Both
        // children must have hit for a join to see the same local layout.
        let chunk = self.previous?.code.get(self.current.code.len())?.as_ref()?;
        if &chunk.input != input {
            return None;
        }
        let start = d.cells.len();
        let value = chunk.emit(d, origin);
        self.reused.cells += d.cells.len() - start;
        if input.is_some() {
            self.reused.leaves += 1;
        } else {
            self.reused.joins += 1;
        }
        self.current.code.push(Some(chunk.clone()));
        self.current.ends.push(d.cells.len());
        Some(value)
    }
}

impl Driver<'_> {
    pub(super) fn render_document(&mut self, env: &mut Env, n: &Node) -> Check<Data> {
        let format = env
            .get(yumark::FORMAT)
            .cloned()
            .ok_or_else(|| unsupported(n))?;
        let path = self
            .render_code
            .as_ref()
            .and_then(|c| c.path(self, &format, n));
        let (method, count, paragraph, leaves) = if let Some(p) = &path {
            (
                "render_inline",
                p.len(),
                n.kind() == K::BlockDocumentExpression,
                Vec::new(),
            )
        } else {
            let plan = yumark::run(n)?;
            (plan.method, plan.leaves.len(), plan.paragraph, plan.leaves)
        };
        self.attached
            .renderer(method)
            .ok_or_else(|| unsupported(n))?;
        if count > 1 {
            self.attached.join_inline().ok_or_else(|| unsupported(n))?;
        }
        // A nested quote cannot borrow its enclosing traversal's cursor.
        let mut cache = self.render_code.take();
        let mut cursor = cache.as_mut().and_then(|c| {
            if method != "render_inline" || count < 2 {
                return None;
            }
            c.start(self, &format, n, count, path.is_some())
        });
        let mut visit = |event: Visit<'_>| {
            let step = match event {
                Visit::Step(step) => step,
                Visit::Sibling(len) => {
                    return Ok(cursor.as_mut().expect("prechecked path").sibling(self, len));
                }
            };
            let origin = self.cells.len();
            let (origin, state, input, args, site) = match step {
                InlineStep::Leaf(leaf) => {
                    let (key, site) = match leaf {
                        Leaf::Text { value, .. } => {
                            (Data::literal(Value::Text(value.as_str().into())), n)
                        }
                        Leaf::Embedded(node) => {
                            (self.expr(env, &one(node, K::OperatorChain)?)?, node)
                        }
                    };
                    let input = match &key {
                        Data::Scalar(Base::Str, Expr::Literal(Value::Text(text)))
                            if cursor.is_some() && self.cells.len() == origin =>
                        {
                            Some(text.clone())
                        }
                        _ => None,
                    };
                    let state = if input.is_some() {
                        State::Hit
                    } else {
                        State::Dynamic
                    };
                    (origin, state, input, Inputs::One(key), site)
                }
                InlineStep::Join(l, r) => {
                    let state = match (l.state, r.state) {
                        _ if !cursor.as_ref().is_some_and(|c| c.joins) => State::Dynamic,
                        (State::Hit, State::Hit) => State::Hit,
                        (State::Dynamic, _) | (_, State::Dynamic) => State::Dynamic,
                        _ => State::Fresh,
                    };
                    (l.origin, state, None, Inputs::Pair(l.value, r.value), n)
                }
            };
            let start = self.cells.len();
            let steps = self.steps.len();
            if let Some(c) = cursor.as_mut()
                && state == State::Hit
                && let Some(value) = c.replay(self, origin, &input)
            {
                return Ok(Drawn {
                    value,
                    origin,
                    state: State::Hit,
                });
            }
            let value = match args {
                Inputs::One(key) => {
                    self.call_dictionary(env, format.clone(), method, key, site, n)?
                }
                Inputs::Pair(left, right) => self.call_unary(
                    apply::CallScope::direct(env),
                    format.clone(),
                    "join_inline",
                    attached::UnaryArgs::Pair(left, right),
                    n,
                    n,
                )?,
            };
            let mut saved = State::Dynamic;
            if let Some(c) = cursor.as_mut() {
                let part = if state == State::Dynamic {
                    None
                } else {
                    Fragment::save(self, input, origin, start, steps, &value)
                };
                if part.is_some() {
                    saved = State::Fresh;
                }
                c.current.code.push(part);
                c.current.ends.push(self.cells.len());
            }
            Ok::<_, Diagnostic>(Drawn {
                value,
                origin,
                state: saved,
            })
        };
        let result = match path {
            Some(path) => path.fold(visit).map(Some),
            None => yumark::fold_inline(&leaves, |step| visit(Visit::Step(step))),
        };
        self.render_code = cache;
        let drawn = result?.ok_or_else(|| unsupported(n))?.value;
        if paragraph {
            self.attached
                .renderer("render_block")
                .ok_or_else(|| unsupported(n))?;
            self.call_dictionary(env, format, "render_block", drawn, n, n)
        } else {
            Ok(drawn)
        }
    }
}
