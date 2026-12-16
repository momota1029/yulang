//! Lower in the ordinary postorder. Cache only the append IR of a
//! closed string renderer. Each embedding is still compiled in place,
//! and the VM evaluates every instruction on each invocation.
use super::super::yumark::{self, InlineStep, Leaf};
use super::*;

mod fragment;
use fragment::Fragment;

#[derive(Default)]
pub(super) struct Cache {
    old: Saved,
    next: Vec<Run>,
    reused: Reused,
}

#[derive(Default)]
struct Reused {
    leaves: usize,
    joins: usize,
    cells: usize,
}

#[derive(Default, Clone)]
pub(super) struct Saved(Rc<Vec<Run>>);

struct Run {
    owner: String,
    depth: usize,
    code: Vec<Option<Rc<Fragment>>>,
}

impl Cache {
    pub(super) fn new(old: Option<&Saved>) -> Self {
        Self {
            old: old.cloned().unwrap_or_default(),
            ..Self::default()
        }
    }

    pub(super) fn finish(self, stats: &mut InferenceStats) -> Saved {
        stats.reused_render_leaves = self.reused.leaves;
        stats.reused_render_joins = self.reused.joins;
        stats.reused_render_cells = self.reused.cells;
        Saved(Rc::new(self.next))
    }

    fn start(
        &mut self,
        d: &Driver<'_>,
        format: &Data,
        site: &Node,
        count: usize,
    ) -> Option<Cursor<'_>> {
        let Data::Record(Some(owner), _) = format else {
            return None;
        };
        d.attached.closed_leaf(d.lib, owner, site)?;
        let size = count * 2 - 1;
        let previous =
            self.old.0.get(self.next.len()).filter(|run| {
                run.owner == *owner && run.depth == d.depth && run.code.len() == size
            });
        self.next.push(Run {
            owner: owner.clone(),
            depth: d.depth,
            code: Vec::with_capacity(size),
        });
        Some(Cursor {
            previous,
            current: self.next.last_mut()?,
            joins: d.attached.closed_join(d.lib, owner).is_some(),
            reused: &mut self.reused,
        })
    }
}

struct Cursor<'a> {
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
        Some(value)
    }
}

impl Driver<'_> {
    pub(super) fn render_document(&mut self, env: &mut Env, n: &Node) -> Check<Data> {
        let plan = yumark::run(n)?;
        let method = plan.method;
        self.attached
            .renderer(method)
            .ok_or_else(|| unsupported(n))?;
        if plan.leaves.len() > 1 {
            self.attached.join_inline().ok_or_else(|| unsupported(n))?;
        }
        let format = env
            .get(yumark::FORMAT)
            .cloned()
            .ok_or_else(|| unsupported(n))?;
        // A nested quote cannot borrow its enclosing traversal's cursor.
        let mut cache = self.render_code.take();
        let mut cursor = cache.as_mut().and_then(|c| {
            if method != "render_inline" || plan.leaves.len() < 2 {
                return None;
            }
            c.start(self, &format, n, plan.leaves.len())
        });
        let result = yumark::fold_inline(&plan.leaves, |step: InlineStep<'_, Leaf, Drawn>| {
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
            }
            Ok::<_, Diagnostic>(Drawn {
                value,
                origin,
                state: saved,
            })
        });
        self.render_code = cache;
        let drawn = result?.ok_or_else(|| unsupported(n))?.value;
        if plan.paragraph {
            self.attached
                .renderer("render_block")
                .ok_or_else(|| unsupported(n))?;
            self.call_dictionary(env, format, "render_block", drawn, n, n)
        } else {
            Ok(drawn)
        }
    }
}
