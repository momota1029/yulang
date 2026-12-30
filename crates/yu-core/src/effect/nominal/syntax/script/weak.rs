//! §4.7. A computed function has one argument and one result position
//! per application level. Aliases and protected callbacks keep its key.
//! Fresh.Interval.UnionFlow.WeakCalls projects these equalities with
//! all other constraints, before code specialization.
use super::*;
use crate::inference::Instantiation;

#[derive(Default)]
pub(super) struct Groups {
    paths: HashMap<(usize, Projection), usize>,
    positions: Vec<Position>,
    pub ties: Vec<(usize, usize)>,
    // A private read has the type of the shared position, but a
    // conversion applied to this occurrence needs the supplied tag.
    cast_sources: HashMap<usize, Base>,
    // A replacement contributes an element, not another list. Wait
    // until invariant list transfers have revealed all fixed targets.
    pub replacements: Vec<(usize, usize)>,
}

struct Position {
    mode: Instantiation,
    first: Option<usize>,
    limit: usize,
}

#[derive(Hash, Eq, PartialEq)]
enum Projection {
    Argument,
    Result,
    Item(usize, usize),
    Field(Option<String>, String),
}

impl Groups {
    pub(super) fn mode(&self, key: usize) -> Instantiation {
        self.positions[key].mode
    }

    pub(super) fn shared_center(&mut self) -> usize {
        self.fresh(0, Instantiation::Shared)
    }

    fn fresh(&mut self, limit: usize, mode: Instantiation) -> usize {
        let key = self.positions.len();
        self.positions.push(Position {
            first: None,
            limit,
            mode,
        });
        key
    }

    fn project(&mut self, key: usize, field: Projection) -> usize {
        *self.paths.entry((key, field)).or_insert_with(|| {
            let id = self.positions.len();
            self.positions.push(Position {
                mode: Instantiation::Shared,
                first: None,
                limit: self.positions[key].limit,
            });
            id
        })
    }

    // One edge pair per subsequent use, even when passed through aliases.
    fn record(&mut self, key: usize, slot: usize) {
        let anchor = *self.positions[key].first.get_or_insert(slot);
        if anchor != slot {
            self.ties.push((anchor, slot));
        }
    }
}

impl Driver<'_> {
    pub(super) fn restrict_binding(&mut self, v: Data, body: &Node, env: &Env) -> Data {
        if let Data::Pending(i) = v {
            return if self.list_writer(i).is_some() {
                v
            } else {
                self.delayed_copy(i)
            };
        }
        if let Data::Sequence(i) = v {
            return self.bind_list(i, body);
        }
        if let Data::Handler(spec, Some(mut bound)) = v {
            let limit = self.effects.next_local;
            if bound.weak.is_none() {
                Rc::make_mut(&mut bound).weak =
                    Some(self.weak.fresh(limit, self.application_mode(env, body)));
            }
            return Data::Handler(spec, Some(bound));
        }
        if !matches!(
            v,
            Data::Lambda(..)
                | Data::Thunk(..)
                | Data::Function(_)
                | Data::Closure(_)
                | Data::Partial(_)
                | Data::Fold(_)
                | Data::Keyed(_, _)
                | Data::Arithmetic(..)
                | Data::Callback(_)
        ) {
            return v;
        }
        let value = super::super::expressions::strip(body).is_ok_and(|chain| {
            single(&chain).is_ok_and(|head| {
                matches!(head.kind(), K::LambdaExpression | K::IdentifierExpression)
            }) || matches!(&v, Data::Callback(cb) if cb.quantified)
                && chain.last_child().is_some_and(|n| n.kind() == K::FieldTail)
        });
        if value {
            v
        } else {
            Data::Restricted(
                self.weak
                    .fresh(self.effects.next_local, self.application_mode(env, body)),
                Rc::new(v),
            )
        }
    }

    pub(super) fn cast_source(&self, value: &Data) -> Option<Base> {
        match value {
            Data::Inferred(Expr::Read(id), None) => self.weak.cast_sources.get(id).copied(),
            _ => value.upper_tag(),
        }
    }

    pub(super) fn cast_operand(&self, mut value: Data) -> Data {
        if let Data::Inferred(Expr::Read(id), bound @ None) = &mut value {
            *bound = self.weak.cast_sources.get(id).copied();
        }
        value.represented()
    }

    fn weak_position(&mut self, key: usize, input: bool, value: Data) -> Data {
        let source = if input && !self.casts.is_empty() {
            self.cast_source(&value)
        } else {
            None
        };
        match value {
            Data::Scalar(_, expr) | Data::Inferred(expr, _) => {
                // A private occurrence must not widen the original binding
                // of an argument that is also used outside this call.
                self.weak.record(key, self.cells.len());
                let occurrence = self.inferred(expr);
                if let (Some(base), Data::Inferred(Expr::Read(id), _)) = (source, &occurrence) {
                    self.weak.cast_sources.insert(*id, base);
                }
                occurrence
            }
            Data::Tuple(mut items) => {
                let arity = items.len();
                for (i, x) in Rc::make_mut(&mut items).iter_mut().enumerate() {
                    let child = self.weak.project(key, Projection::Item(arity, i));
                    *x = self.weak_position(child, input, x.clone());
                }
                Data::Tuple(items)
            }
            Data::Record(owner, mut fields) => {
                // Fields need not have been supplied in the same order.
                let mut entries: Vec<_> = Rc::make_mut(&mut fields).iter_mut().collect();
                entries.sort_unstable_by_key(|(name, _)| *name);
                for (name, x) in entries {
                    let child = self
                        .weak
                        .project(key, Projection::Field(owner.clone(), name.clone()));
                    *x = self.weak_position(child, input, x.clone());
                }
                Data::Record(owner, fields)
            }
            Data::Lambda(..)
            | Data::Thunk(..)
            | Data::Closure(_)
            | Data::Function(_)
            | Data::Partial(_)
            | Data::Fold(_)
            | Data::Keyed(_, _)
            | Data::Arithmetic(..)
            | Data::Callback(_)
                if !input =>
            {
                Data::Restricted(key, Rc::new(value))
            }
            other => other,
        }
    }

    // A partially applied handler postpones the computation but must
    // allocate its weak input position at the same application level.
    pub(super) fn advance_weak(&mut self, key: &mut Option<usize>) -> Option<usize> {
        let current = key.take()?;
        if self.weak.mode(current) == Instantiation::Fresh {
            return None;
        }
        *key = Some(self.weak.project(current, Projection::Result));
        Some(self.weak.project(current, Projection::Argument))
    }

    pub(super) fn weak_use(
        &mut self,
        key: Option<usize>,
        input: bool,
        value: Data,
        site: &Node,
    ) -> Check<Data> {
        let Some(key) = key else { return Ok(value) };
        let limit = self.weak.positions[key].limit;
        if limit < self.effects.next_local && !value.within_scope(limit) {
            return Err(mismatch(site));
        }
        Ok(self.weak_position(key, input, value))
    }

    pub(super) fn restricted_call(
        &mut self,
        key: usize,
        scope: apply::CallScope<'_>,
        callee: Data,
        arg: Data,
        site: &Node,
    ) -> Check<Data> {
        let mut output = Some(key);
        let input = self.advance_weak(&mut output);
        // A stored binary method still dispatches on the solved argument.
        // The private occurrence participates in weak equalities as usual,
        // but must carry the representation chosen at this application.
        let selected = match &callee {
            Data::Keyed(_, attached::PendingInput::Key(..)) => arg.upper_tag(),
            _ => None,
        };
        let mut arg = self.weak_use(input, true, arg, site)?;
        if let Data::Inferred(_, tag @ None) = &mut arg {
            *tag = selected;
        }
        let result = self.supply_in(scope, callee, arg, site)?;
        self.weak_use(output, false, result, site)
    }
}
