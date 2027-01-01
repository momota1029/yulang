//! Compile the stable part of a solved scheme. The names here are
//! formal keys or per-execution slots, never ports in a caller's graph.
//! See OpeningProgram.execute_exact and OpeningSlots.exact_opening.
use super::*;
#[cfg(test)]
mod tests;
use smallvec::SmallVec;
use std::sync::{
    OnceLock,
    atomic::{AtomicBool, Ordering},
};

#[derive(Default)]
pub(super) struct Cache {
    seen: AtomicBool,
    ready: OnceLock<Box<Program>>,
    relation: OnceLock<Option<Box<matched::Relation>>>,
}

impl std::fmt::Debug for Cache {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Cache")
    }
}

impl Cache {
    pub(super) fn relation(&self, scheme: &Scheme, direct: usize) -> Option<&matched::Relation> {
        #[cfg(test)]
        if !matches!(tests::MODE.get(), tests::Mode::Normal) {
            return None;
        }
        self.relation
            .get_or_init(|| matched::Relation::read(scheme).map(Box::new))
            .as_deref()
            .filter(|r| r.arity() <= direct)
    }

    pub(super) fn get(
        &self,
        dom: &Arc<Ty>,
        row: &ArrowRows,
        cod: &Arc<Ty>,
        arithmetic: &[Requirement],
    ) -> Option<&Program> {
        #[cfg(test)]
        match tests::MODE.get() {
            tests::Mode::Recursive => return None,
            tests::Mode::Compile => self.seen.store(true, Ordering::Relaxed),
            tests::Mode::Normal => (),
        }
        if let Some(plan) = self.ready.get() {
            return Some(plan);
        }
        // Single-use definitions keep the recursive interpreter. The
        // hint publishes no data; OnceLock owns all synchronization.
        if !self.seen.swap(true, Ordering::Relaxed) {
            return None;
        }
        Some(self.ready.get_or_init(|| {
            let mut builder = Builder::default();
            builder.filter.arithmetic = arithmetic;
            builder.program.plain_root = plain(row);
            builder.stage(dom, row, cod, true);
            Box::new(builder.program)
        }))
    }
}

#[derive(Default)]
pub(super) struct Program {
    plain_root: bool,
    stack_size: usize,
    bindings: usize,
    code: Vec<Step>,
    // Forwarding one variable needs no separate allocation.
    sources: SmallVec<[Read; 1]>,
}

impl Program {
    pub(super) fn execute(
        &self,
        g: &mut Graph,
        instance: &mut Instance<'_>,
        root: &ArrowRows,
        direct: usize,
    ) -> CallTarget {
        #[cfg(test)]
        tests::RUNS.update(|n| n + 1);
        let mut stack = SmallVec::<[Id; 8]>::with_capacity(self.stack_size);
        let mut slots = Slots::with_capacity(self.bindings);
        let (body, suffix) = self.split_tail(root, direct);
        for step in body {
            let value = match step {
                Step::Input(key, upper) => {
                    let id = key.resolve(&mut slots, instance, g);
                    if let Some(b) = upper {
                        g.require(id, *b);
                    }
                    id
                }
                Step::Output {
                    lower,
                    arity,
                    range,
                } => {
                    let id = Instance::start_output(g, *lower, *arity);
                    for key in &self.sources[range.clone()] {
                        let from = key.resolve(&mut slots, instance, g);
                        Instance::connect_output(g, id, from, *lower, *arity);
                    }
                    id
                }
                Step::Literal(b) => g.literal(*b),
                Step::Top => {
                    let id = g.port();
                    g.annotate_top(id);
                    id
                }
                Step::List {
                    key,
                    lower,
                    upper,
                    kind,
                    origin,
                    pos,
                } => {
                    // A literal item contributes no names, even when
                    // opening is skipped at an already bound center.
                    let center = instance.lists.intern(*key, || {
                        let id = g.literal(*lower);
                        if let Some(b) = upper {
                            g.require(id, *b);
                        }
                        id
                    });
                    g.reopen_item(center, *origin, *pos);
                    g.sequence(center, *pos, *kind)
                }
                Step::BeginProduct => g.port(),
                Step::Product(ty) => {
                    let Ty::Product(fields, _) = ty.as_ref() else {
                        unreachable!()
                    };
                    let base = stack.len() - fields.len();
                    let items = fields.keys().cloned().zip(stack.drain(base..)).collect();
                    let id = stack.pop().unwrap();
                    g.product(id, items, true);
                    id
                }
                Step::Hole(ty, pos) => instance.open(g, ty, *pos),
                Step::Name => Instance::named_input(g, stack.pop().unwrap()),
                Step::Plain(pos) => {
                    let output = stack.pop().unwrap();
                    let input = stack.pop().unwrap();
                    let stage = graph::Arrow {
                        input,
                        output,
                        latent: g.row(),
                    };
                    Instance::materialize(g, stage, false, *pos)
                }
                Step::Finish(row, pos) => {
                    let output = stack.pop().unwrap();
                    let input = stack.pop().unwrap();
                    let arrow = instance.finish_stage(g, input, row, output);
                    Instance::materialize(g, arrow, row.block_document, *pos)
                }
            };
            stack.push(value);
            debug_assert!(stack.len() <= self.stack_size);
        }
        // SpineProjection.recover. The unfinished inputs are already
        // on the stack. Close stages inside out, retaining only the
        // last live value and a link to each directly consumed stage.
        debug_assert_eq!(stack.len(), 2 + suffix.len());
        debug_assert_eq!(slots.len(), self.bindings);
        let mut output = CallTarget::Value(stack.pop().unwrap());
        for finish in suffix {
            let input = stack.pop().unwrap();
            let stage = match finish {
                Step::Plain(true) => graph::Arrow {
                    input,
                    output,
                    latent: g.row(),
                },
                Step::Finish(rows, true) => instance.finish_stage(g, input, rows, output),
                _ => unreachable!(),
            };
            output = g.direct_stage(stage);
        }
        let input = stack.pop().unwrap();
        let stage = if self.plain_root {
            graph::Arrow {
                input,
                output,
                latent: g.row(),
            }
        } else {
            instance.finish_stage(g, input, root, output)
        };
        if direct != 0 {
            g.direct_stage(stage)
        } else {
            CallTarget::Value(Instance::materialize(
                g,
                stage.ordinary(),
                root.block_document,
                true,
            ))
        }
    }

    // Only the outer codomain can end in a contiguous suffix of finish
    // commands. A record view needs a real port for its immediate result.
    fn split_tail(&self, root: &ArrowRows, direct: usize) -> (&[Step], &[Step]) {
        let mut split = self.code.len();
        if direct > 1 && root.output_record_presence.is_none() {
            for step in self.code.iter().rev().take(direct - 1) {
                match step {
                    Step::Plain(true) => split -= 1,
                    Step::Finish(rows, true) if !rows.block_document => {
                        split -= 1;
                        if rows.output_record_presence.is_some() {
                            break;
                        }
                    }
                    _ => break,
                }
            }
        }
        self.code.split_at(split)
    }
}

enum Step {
    Input(Read, Option<Bound>),
    Output {
        lower: Bound,
        arity: usize,
        range: std::ops::Range<usize>,
    },
    Literal(Bound),
    Top,
    List {
        key: Id,
        lower: Bound,
        upper: Option<Bound>,
        kind: Container,
        origin: ItemOrigin,
        pos: bool,
    },
    BeginProduct,
    Product(Arc<Ty>),
    Hole(Arc<Ty>, bool),
    Name,
    Plain(bool),
    Finish(Arc<ArrowRows>, bool),
}

type Slots = SmallVec<[Id; 8]>;

#[derive(Clone, Copy)]
enum Read {
    Bind(Id),
    Use(usize),
}

impl Read {
    fn resolve(self, slots: &mut Slots, instance: &mut Instance<'_>, g: &mut Graph) -> Id {
        match self {
            Self::Bind(key) => {
                // Captures, demands and earlier holes may already have
                // installed a binding, possibly aliasing another one.
                let id = instance.value(g, key);
                slots.push(id);
                id
            }
            Self::Use(index) => slots[index],
        }
    }
}

#[derive(Default)]
struct Builder<'a> {
    filter: Instance<'a>,
    names: opening::Values,
    pending_inputs: usize,
    program: Program,
}

impl Builder<'_> {
    fn read(names: &mut opening::Values, next: &mut usize, key: Id) -> Read {
        // Existing slots are exactly 0..next, even for sparse formal IDs.
        let i = names.intern(key, || *next);
        if i == *next {
            *next += 1;
            Read::Bind(key)
        } else {
            Read::Use(i)
        }
    }

    fn stage(&mut self, dom: &Arc<Ty>, row: &ArrowRows, cod: &Arc<Ty>, pos: bool) {
        // A stage leaves its domain on the stack throughout the codomain.
        // Closing a directly consumed suffix pops the same inputs later.
        self.program.stack_size = self.program.stack_size.max(self.pending_inputs + 2);
        self.emit(dom, !pos);
        if row.named_input {
            self.program.code.push(Step::Name);
        }
        self.pending_inputs += 1;
        self.emit(cod, pos);
        self.pending_inputs -= 1;
    }

    fn emit(&mut self, node: &Arc<Ty>, pos: bool) {
        let step = match node.as_ref() {
            Ty::Arrow(dom, row, cod) => {
                self.stage(dom, row, cod, pos);
                if plain(row) {
                    Step::Plain(pos)
                } else {
                    Step::Finish(row.clone(), pos)
                }
            }
            v @ (Ty::Input(..) | Ty::Output(..) | Ty::Top) => return self.scalar(v),
            Ty::List(i, item, upper, ListHead::Known(kind, origin)) if matches!(item.as_ref(), Ty::Output(xs, _) if xs.is_empty()) =>
            {
                let Ty::Output(_, lower) = item.as_ref() else {
                    unreachable!()
                };
                Step::List {
                    key: *i,
                    lower: *lower,
                    upper: *upper,
                    kind: *kind,
                    origin: *origin,
                    pos,
                }
            }
            Ty::Product(fields, layout)
                if pos
                    && layout.closed()
                    && layout.declaration.is_none()
                    && fields
                        .values()
                        .all(|v| matches!(v, Ty::Input(..) | Ty::Output(..) | Ty::Top)) =>
            {
                // The unfinished product and its scalar fields coexist.
                self.program.stack_size = self
                    .program
                    .stack_size
                    .max(self.pending_inputs + 1 + fields.len());
                self.program.code.reserve(fields.len() + 2);
                self.program.code.push(Step::BeginProduct);
                for field in fields.values() {
                    self.scalar(field);
                }
                Step::Product(node.clone())
            }
            _ => Step::Hole(node.clone(), pos),
        };
        self.program.code.push(step);
    }

    fn scalar(&mut self, scalar: &Ty) {
        let step = match scalar {
            Ty::Input(i, upper) => Step::Input(
                Self::read(&mut self.names, &mut self.program.bindings, *i),
                *upper,
            ),
            Ty::Top => Step::Top,
            Ty::Output(xs, lower) if xs.is_empty() => Step::Literal(*lower),
            Ty::Output(xs, lower) => {
                // OpeningResidual.instances_exact. Keep the arity before
                // filtering and share the ordered survivors across uses.
                let start = self.program.sources.len();
                self.filter.for_output_input(xs, |_, key| {
                    self.program.sources.push(Self::read(
                        &mut self.names,
                        &mut self.program.bindings,
                        key,
                    ));
                });
                Step::Output {
                    lower: *lower,
                    arity: xs.len(),
                    range: start..self.program.sources.len(),
                }
            }
            _ => unreachable!(),
        };
        self.program.code.push(step);
    }
}

// The name step, if any, was emitted before the codomain. This is
// precisely the case where finish_stage only allocates a fresh row.
pub(super) fn plain(row: &ArrowRows) -> bool {
    let ArrowRows {
        block_document: false,
        output_record_presence: None,
        last: None,
        replay: None,
        arguments,
        named_input: _,
        result,
        families,
        packets,
        repeated,
        suffixes,
    } = row
    else {
        return false;
    };
    arguments.is_empty()
        && result.is_empty()
        && families.is_empty()
        && packets.is_empty()
        && repeated.is_empty()
        && suffixes.is_empty()
}
