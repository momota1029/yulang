//! Compose the value relation of a solved definition with one caller.
//! See MatchedCalls.path_iff. A formal here is never a caller port.
use super::*;
use smallvec::SmallVec;

struct Input {
    name: Id,
    // Relative to the start of a fresh frame. Named occurrences are
    // distinct ports even when the corresponding formal has an alias.
    value: Id,
    occurrence: Id,
    cap: Option<Bound>,
    named: bool,
    effects: Option<Arc<ArrowRows>>,
}

// Arithmetic carriers, dictionary slots and other observable names can
// already be bound by the obligations preceding this call.
enum Source {
    Argument(usize),
    External(Id),
}

#[derive(Clone, Copy)]
pub(super) struct Frame<'a> {
    base: Id,
    // Sorted once per definition. Includes each distinct name once.
    names: &'a [(Id, Id)],
}

impl Frame<'_> {
    pub(super) fn lookup(self, name: Id) -> Option<Id> {
        let k = self.names.binary_search_by_key(&name, |&(i, _)| i).ok()?;
        Some(self.base + self.names[k].1)
    }

    pub(super) fn bindings(self, limit: Id) -> Box<[(Id, Id)]> {
        let n = self.names.partition_point(|&(formal, _)| formal < limit);
        self.names[..n]
            .iter()
            .map(|&(formal, slot)| (self.base + slot, formal))
            .collect()
    }
}

pub(super) struct Relation {
    layout: Option<Box<[(Id, Id)]>>,
    inputs: Box<[Input]>,
    sources: Box<[Source]>,
    lower: Bound,
    width: usize,
}

impl Relation {
    pub(super) fn arity(&self) -> usize {
        self.inputs.len()
    }

    pub(super) fn read(scheme: &Scheme) -> Option<Self> {
        let mut body = &scheme.ty;
        // A later domain or result can rule out composition. Keep short
        // prefixes inline until we know the complete relation is usable.
        let mut inputs = SmallVec::<[Input; 2]>::new();
        let mut size = 0;
        let mut positions = opening::Values::default();
        while let Ty::Arrow(dom, row, cod) = body {
            let Ty::Input(name, cap) = **dom else {
                return None;
            };
            if row.block_document || row.output_record_presence.is_some() {
                return None;
            }
            let index = positions.intern(name, || inputs.len());
            let value = if index < inputs.len() {
                inputs[index].value
            } else {
                size += 1;
                size - 1
            };
            let occurrence = if row.named_input {
                size += 1;
                size - 1
            } else {
                value
            };
            inputs.push(Input {
                name,
                value,
                occurrence,
                cap,
                named: row.named_input,
                effects: (!opening_program::plain(row)).then(|| row.clone()),
            });
            body = cod;
        }
        let Ty::Output(names, lower) = body else {
            return None;
        };
        let mut filter = Instance {
            arithmetic: &scheme.arithmetic,
            ..Default::default()
        };
        let mut sources = SmallVec::<[Source; 1]>::new();
        filter.for_output_input(names, |_, name| {
            sources.push(match positions.get(&name) {
                Some(&col) => Source::Argument(col),
                None => Source::External(name),
            });
        });
        let layout = (inputs.iter().all(|input| input.effects.is_none())
            && sources.iter().all(|s| matches!(s, Source::Argument(_))))
        .then(|| {
            let mut names: Box<[_]> = positions
                .iter()
                .map(|(&name, &col)| (name, inputs[col].value))
                .collect();
            names.sort_unstable_by_key(|&(name, _)| name);
            names
        });
        Some(Self {
            layout,
            inputs: inputs.into_boxed_slice(),
            sources: sources.into_boxed_slice(),
            lower: *lower,
            width: names.len(),
        })
    }

    // Substitution needs one independent name per argument. In
    // particular, a repeated name denotes a join, not the last actual.
    pub(super) fn substitution(&self, arity: usize) -> Option<()> {
        (self.arity() == arity
            && self.layout.as_ref()?.len() == arity
            && !self.inputs.iter().any(|i| i.named))
        .then_some(())
    }

    pub(super) fn arguments(&self) -> impl Iterator<Item = (Id, Option<Bound>)> + '_ {
        self.inputs.iter().map(|i| (i.name, i.cap))
    }

    pub(super) fn result(&self) -> (Bound, impl ExactSizeIterator<Item = usize> + '_) {
        (
            self.lower,
            self.sources.iter().map(|s| match *s {
                Source::Argument(col) => col,
                Source::External(_) => unreachable!("substitution requires a closed layout"),
            }),
        )
    }

    pub(super) fn frame(&self, g: &Graph) -> Option<Frame<'_>> {
        Some(Frame {
            base: g.next_port(),
            names: self.layout.as_deref()?,
        })
    }

    // FrameOffsets. The only per-use substitution is addition of the
    // base. A fresh result and the occurrence ports are still needed
    // for contextual demands, diagnostics, columns and representations.
    pub(super) fn link(&self, g: &mut Graph, frame: Frame<'_>) -> CallTarget {
        for input in &self.inputs {
            let id = frame.base + input.value;
            if id == g.next_port() {
                g.port();
            }
            if let Some(cap) = input.cap {
                g.require(id, cap);
            }
            if input.named {
                let port = Instance::named_input(g, id);
                debug_assert_eq!(port, frame.base + input.occurrence);
            }
        }
        let exit = Instance::start_output(g, self.lower, self.width);
        for source in &self.sources {
            let Source::Argument(col) = *source else {
                unreachable!()
            };
            let from = frame.base + self.inputs[col].value;
            Instance::connect_output(g, exit, from, self.lower, self.width);
        }
        let mut output = CallTarget::Value(exit);
        for input in self.inputs.iter().rev() {
            let latent = g.row();
            output = g.direct_stage(graph::Arrow {
                input: frame.base + input.occurrence,
                output,
                latent,
            });
        }
        output
    }

    pub(super) fn compose(&self, g: &mut Graph, frame: &mut Instance<'_>) -> CallTarget {
        // Keep the value reached by the name separate from its labelled
        // argument occurrence. Only the latter receives the actual.
        let mut entries = SmallVec::<[(Id, Id); 4]>::with_capacity(self.inputs.len());
        for input in &self.inputs {
            let value = frame.value(g, input.name);
            if let Some(cap) = input.cap {
                g.require(value, cap);
            }
            let occurrence = if input.named {
                Instance::named_input(g, value)
            } else {
                value
            };
            entries.push((value, occurrence));
        }
        let exit = Instance::start_output(g, self.lower, self.width);
        for source in &self.sources {
            let from = match *source {
                Source::Argument(col) => entries[col].0,
                Source::External(name) => frame.value(g, name),
            };
            Instance::connect_output(g, exit, from, self.lower, self.width);
        }
        // Call stages remain observable to row routing and dispatch.
        let mut result = CallTarget::Value(exit);
        for (input, &(_, port)) in self.inputs.iter().zip(&entries).rev() {
            let stage = match &input.effects {
                Some(rows) => frame.finish_stage(g, port, rows, result),
                None => graph::Arrow {
                    input: port,
                    output: result,
                    latent: g.row(),
                },
            };
            result = g.direct_stage(stage);
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_relation_keeps_sparse_names_aliases_and_distinct_returns() {
        let key = Id::MAX - 22;
        for external in [false, true] {
            for named in [false, true] {
                for lower in [Bound::NEVER, Bound::scalar(Base::Bool)] {
                    let mut body = Ty::Output(
                        if external {
                            vec![key, 9, 1, 9]
                        } else {
                            vec![key, 1]
                        },
                        lower,
                    );
                    for name in [key, 1, key] {
                        let mut row = ArrowRows::pure_application();
                        row.named_input = named;
                        body = Ty::Arrow(
                            Arc::new(Ty::Input(name, Some(Bound::scalar(Base::Bool)))),
                            Arc::new(row),
                            Arc::new(body),
                        );
                    }
                    let scheme = Scheme::scalar_function(body, None, Box::default());
                    assert!(scheme.program.relation(&scheme, 2).is_none());
                    let relation = scheme.program.relation(&scheme, 3).unwrap();
                    let run = |shared| {
                        let mut g = Graph::default();
                        let mut returns = Vec::new();
                        for n in 0..3 {
                            let mut frame = Instance::default();
                            if external && n != 0 {
                                let external = g.port();
                                frame.values.insert(key, external);
                                frame.values.insert(9, external);
                            }
                            let mut target = if shared && !external {
                                let base = g.next_port();
                                let offsets = relation.frame(&g).unwrap();
                                assert_eq!(offsets.lookup(key), Some(base));
                                assert_eq!(offsets.lookup(1), Some(base + 1 + usize::from(named)));
                                assert_eq!(offsets.lookup(9), None);
                                assert_eq!(
                                    offsets.bindings(key).as_ref(),
                                    &[(offsets.lookup(1).unwrap(), 1)]
                                );
                                relation.link(&mut g, offsets)
                            } else if shared {
                                relation.compose(&mut g, &mut frame)
                            } else {
                                let Ty::Arrow(dom, row, cod) = &scheme.ty else {
                                    unreachable!()
                                };
                                frame.open_consumed(&mut g, dom, row, cod, 3)
                            };
                            while target.value().is_none() {
                                let stage = target.arrow(&g).unwrap();
                                returns.push((stage.input, stage.latent));
                                target = stage.output;
                            }
                            returns.push((target.expect_value(), Id::MAX));
                        }
                        (returns, g.opening_trace(), g.row())
                    };
                    assert_eq!(run(true), run(false));
                }
            }
        }
    }
}
