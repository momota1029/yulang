//! A recursive call can reuse the current specialization, including
//! when another member of the same SCC makes the call.
//! Keep the identity of the resolved definition and the active delimiters.
//! ScriptTail.parallel requires staging before rebinding any parameter.
use super::*;

mod invoke;
mod products;
mod returned;
mod tree;
use crate::effect::nominal::syntax::script::bindings::Definition;
pub(super) use tree::Tree;

enum Target {
    Definition(Node, usize),
    Returned { root: usize, unit: bool },
}

enum Origin<'a> {
    Function(&'a Definition),
    Dictionary(&'a attached::Body, usize),
}

pub(super) struct Loop {
    target: Target,
    entry: usize,
    first: usize,
    start: usize,
    returns: Vec<invoke::Use>,
    depth: usize,
    pub(super) active: Vec<usize>,
    pub(super) table: Option<late::Table>,
    initial: Env,
    params: Vec<(String, usize)>,
    products: Vec<String>,
    transferable: bool,
}

impl Driver<'_> {
    pub(in super::super) fn function_body(
        &mut self,
        f: &Definition,
        local: &mut Env,
        bound_at: Option<usize>,
        site: &Node,
    ) -> Check<Data> {
        if !f.recursive.get() {
            return self.call_body(local, &f.body);
        }
        self.recursive_body(Origin::Function(f), local, bound_at, site)
    }

    pub(in super::super) fn dictionary_body(
        &mut self,
        method: &attached::Body,
        height: usize,
        local: &mut Env,
        site: &Node,
    ) -> Check<Data> {
        self.recursive_body(Origin::Dictionary(method, height), local, None, site)
    }

    fn recursive_body(
        &mut self,
        origin: Origin<'_>,
        local: &mut Env,
        bound_at: Option<usize>,
        site: &Node,
    ) -> Check<Data> {
        // §6.3. Descending through a prerequisite may reach the same
        // method at a smaller dictionary. That specialization has its
        // own argument layout. Re-entry at equal height still checks
        // every argument leaf before transferring control.
        let (body, height) = match origin {
            Origin::Function(f) => (&f.body, 0),
            Origin::Dictionary(m, h) => (&m.expr, h),
        };
        let member = matches!(origin, Origin::Dictionary(..));
        // A partial application already bound before this region is an
        // input to it, even when it calls the very same definition.
        if let Some(index) = self.effects.tails.iter().rposition(|frame| {
            matches!(&frame.target, Target::Definition(active,h) if active == body && *h <= height)
                && bound_at.is_none_or(|pc| pc >= frame.entry)
        }) {
            self.reenter_tree(index, local, site)?;
            let frame = &self.effects.tails[index];
            if !frame.transferable
                || frame.initial.names.len() != local.names.len()
                || frame
                    .initial
                    .names
                    .iter()
                    .any(|(key, x)| match (x, local.get(key)) {
                        (Data::Tuple(t), value) if t.is_empty() => {
                            !matches!(value, Some(Data::Tuple(t)) if t.is_empty())
                        }
                        (Data::Computation(a), Some(Data::Computation(b))) => {
                            frame.active != self.effects.active || !Rc::ptr_eq(a, b)
                        }
                        (Data::Handler(a, Some(x)), Some(Data::Handler(b, Some(y)))) => {
                            frame.active != self.effects.active
                                || !Rc::ptr_eq(a, b)
                                || !x.same_arms(y, &self.effects)
                        }
                        (Data::Computation(_) | Data::Handler(..), _) => true,
                        _ => false,
                    })
                || frame.initial.visible.exits().ne(local.visible.exits())
                || frame.initial.loop_label != local.loop_label
                || frame.initial.condition != local.condition
            {
                return Err(unsupported(site));
            }
            let entry = frame.entry;
            let params = frame.arguments(local, &self.effects, site)?;
            if self.depth != frame.depth + 1
                || !tail_position(site, body, member)
                || frame.active != self.effects.active
            {
                return self.invoke_recursive(index, local, params, site);
            }
            if !self
                .effects
                .same_visibility(&frame.initial.visible, &local.visible)
            {
                return Err(unsupported(site));
            }
            let mut moves = Vec::with_capacity(params.len());
            for (arg, to) in params {
                // Frame.skip_self. A tail jump retains this window. The
                // fresh window in invoke_recursive still needs every leaf.
                if matches!(&arg, Data::Scalar(_, Expr::Read(i)) | Data::Inferred(Expr::Read(i), _)
                    if *i == to + 1)
                {
                    continue;
                }
                let from = if let Data::Closure(i) = arg {
                    let tmp = self.copy_closure(i, site)?;
                    self.steps.push(Step::Set { to: tmp, from: i });
                    tmp
                } else {
                    self.stage_argument(arg, to, site)?
                };
                moves.push(Step::Set { to, from });
            }
            self.steps.extend(moves);
            self.steps.push(Step::Jump(entry));
            return Ok(Data::Never(None));
        }

        let mut names: Vec<_> = local.names.keys().cloned().collect();
        let keys = match origin {
            Origin::Function(f) => f
                .inferred
                .get()
                .map(|s| s.dictionary_inputs(f))
                .unwrap_or_default(),
            Origin::Dictionary(..) => Vec::new(),
        };
        names.sort_unstable();
        let mut params = Vec::new();
        let mut products = Vec::new();
        let mut leaves = PRODUCT_LIMIT;
        let mut transferable = true;
        // Packing the initial tree emits one slot per node. Recursive
        // calls save the entire [first, body_end) window, so keep the
        // input outside it. Recipe scratch is written immediately before
        // Make. Only the copied root and slice cursors are live at entry.
        for name in &names {
            self.enter_tree(local.names.get_mut(name).unwrap(), site)?;
        }
        let first = self.cells.len();
        let table = self.prepare_thunks(local, &names, site)?;
        for name in names {
            let value = local.names.get_mut(&name).unwrap();
            match value {
                Data::Packed(_) | Data::Variant(..) => {
                    if !self.tree_argument(value, site)? {
                        transferable = false;
                        continue;
                    }
                    products.push(name);
                }
                // A dictionary key already selected a concrete entry.
                // Keep that type available to subsequent selections.
                Data::Scalar(base, e) if member || keys.contains(&name) => {
                    let slot = self.cells.len();
                    *value = self.store(*base, e.clone());
                    params.push((name, slot));
                }
                Data::Scalar(_, e) | Data::Inferred(e, _) => {
                    let slot = self.cells.len();
                    *value = self.inferred(e.clone());
                    params.push((name, slot));
                }
                Data::Sequence(_) | Data::Pending(_) => {
                    let slot = self.cells.len();
                    *value = self.snapshot(value, site)?;
                    params.push((name, slot));
                }
                Data::Callback(cb) if !cb.unit_thunk() => {
                    // Unlike the rotating thunks, each other callback
                    // must retain its original set of entry points.
                    let Port::Closure(from) = self.port(cb.callee.clone(), site)? else {
                        return Err(unsupported(site));
                    };
                    let slot = self.copy_closure(from, site)?;
                    self.steps.push(Step::Set { to: slot, from });
                    Rc::make_mut(cb).callee = Data::Closure(slot);
                    params.push((name, slot));
                }
                Data::Callback(cb) if table.is_some() => {
                    let Data::Closure(slot) = cb.callee else {
                        return Err(unsupported(site));
                    };
                    params.push((name, slot));
                }
                Data::Tuple(t) if t.is_empty() => (),
                Data::Tuple(_) | Data::Record(..) => {
                    if self.prepare_product(value, &mut leaves, 0, member) {
                        products.push(name);
                    } else {
                        transferable = false;
                    }
                }
                // Static captures are reused only after checking their
                // identity and permissions at each recursive call.
                Data::Computation(_) => (),
                Data::Handler(spec, Some(_)) if spec.parameters.unary() && spec.queue.is_none() => {
                }
                Data::Abstract(_) if matches!(origin, Origin::Function(f) if f.scheme.is_some()) => {
                }
                _ => transferable = false,
            }
        }
        if transferable {
            params.sort_unstable_by_key(|(_, to)| *to);
            // Probe a future recursive caller before its intervening
            // handlers exist. This address never names a user handler.
            local.visible.push(self.steps.len());
            self.steps.push(Step::Jump(self.steps.len() + 1));
        }
        self.effects.tails.push(Loop {
            first,
            start: self.effects.sends.len(),
            returns: Vec::new(),
            target: Target::Definition(body.clone(), height),
            entry: self.steps.len(),
            depth: self.depth,
            active: self.effects.active.clone(),
            initial: local.clone(),
            transferable,
            table,
            params,
            products,
        });
        let result = self.call_body(local, body);
        self.end_loop(result, site)
    }

    fn end_loop(&mut self, result: Check<Data>, site: &Node) -> Check<Data> {
        let frame = self.effects.tails.pop().unwrap();
        if frame.returns.is_empty() {
            result
        } else {
            self.finish_recursive(frame, result?, site)
        }
    }

    // Use a private occurrence. Widening a loop parameter must not
    // change an earlier binding outside this specialization.
    pub(super) fn stage_argument(&mut self, arg: Data, to: usize, site: &Node) -> Check<usize> {
        let from = self.cells.len();
        match arg {
            Data::Sequence(_) | Data::Pending(_) => {
                self.snapshot(&arg, site)?;
            }
            _ => {
                self.push(arg.scalar(site)?.1, Event::Private);
            }
        }
        self.same_layout(to, from, site)?;
        self.weak.ties.push((to, from));
        Ok(from)
    }
}

impl Loop {
    fn arguments(&self, local: &Env, effects: &Effects, site: &Node) -> Check<Vec<(Data, usize)>> {
        let mut moves = self
            .params
            .iter()
            .map(|(name, to)| {
                let arg = local.get(name).ok_or_else(|| unsupported(site))?;
                let value = match (self.initial.get(name), arg) {
                    (Some(Data::Callback(original)), Data::Callback(f)) => {
                        let Data::Closure(i) = f.callee else {
                            return Err(unsupported(site));
                        };
                        let root = effects.origin(i);
                        let related = if original.unit_thunk() {
                            self.table.as_ref().is_some_and(|t| t.accepts(root))
                        } else {
                            root == effects.origin(*to)
                        };
                        if !related || !original.interchangeable(f, local, effects) {
                            return Err(unsupported(site));
                        }
                        Data::Closure(i)
                    }
                    (Some(Data::Scalar(a, _)), Data::Scalar(b, _)) if a == b => arg.clone(),
                    (
                        Some(Data::Inferred(..) | Data::Sequence(_) | Data::Pending(_)),
                        Data::Scalar(..)
                        | Data::Inferred(..)
                        | Data::Sequence(_)
                        | Data::Pending(_),
                    ) => arg.clone(),
                    _ => return Err(mismatch(site)),
                };
                Ok((value, *to))
            })
            .collect::<Check<Vec<_>>>()?;
        if !self.products.is_empty() {
            for name in &self.products {
                let initial = self.initial.get(name).ok_or_else(|| unsupported(site))?;
                let actual = local.get(name).ok_or_else(|| unsupported(site))?;
                if !products::collect(initial, actual, local, effects, &mut moves) {
                    return Err(unsupported(site));
                }
            }
            moves.sort_unstable_by_key(|(_, to)| *to);
        }
        Ok(moves)
    }
}

impl Effects {
    pub(super) fn callers(&self) -> impl Iterator<Item = usize> + '_ {
        self.tails
            .iter()
            .filter(|frame| frame.transferable)
            .map(|frame| frame.entry - 1)
    }

    pub(super) fn denied_callers<'a>(
        &'a self,
        env: &'a Env,
        parent: u64,
    ) -> impl Iterator<Item = usize> + 'a {
        self.callers()
            .filter(move |id| !env.visible.admits(*id, parent))
    }

    pub(super) fn same_visibility(&self, a: &Visibility, b: &Visibility) -> bool {
        a.conditions().eq(b.conditions())
            && a.exits().eq(b.exits())
            && self.active.iter().all(|&id| {
                self.parents[&id]
                    .iter()
                    .all(|&parent| a.admits(id, parent) == b.admits(id, parent))
            })
    }
}

// Only the final complete application, never an infix operand or a guard.
// Direct conditional arms and unlabelled symbol cases inherit tail position.
pub(super) fn result_position(site: &Node, body: &Node) -> bool {
    tail_position(site, body, false)
}

fn tail_position(site: &Node, body: &Node, member: bool) -> bool {
    let Some(mut n) = site.parent() else {
        return false;
    };
    if n.kind() != K::OperatorChain
        || n.last_child().as_ref() != Some(site)
        || !member && !n.first_child().is_some_and(|id| value_name(&id))
        || !n.children().skip(1).all(|c| {
            matches!(c.kind(), K::MlArgument | K::CallTail)
                || member && matches!(c.kind(), K::FieldTail | K::IndexTail)
        })
    {
        return false;
    }
    while &n != body {
        let Some(parent) = n.parent() else {
            return false;
        };
        match parent.kind() {
            K::OperatorChain if parent.children().count() == 1 => (),
            K::Statement
            | K::IndentedStatementBlock
            | K::BracedStatementBlockExpression
            | K::IfArm
            | K::ElseArm
            | K::CaseArm
                if parent.last_child().as_ref() == Some(&n) => {}
            // Without an else a successful branch still owes a just.
            K::IfExpression
                if matches!(n.kind(), K::IfArm | K::ElseArm)
                    && parent
                        .last_child()
                        .is_some_and(|arm| arm.kind() == K::ElseArm) => {}
            K::CaseBlock if n.kind() == K::CaseArm => (),
            K::CaseExpression if n.kind() == K::CaseBlock => (),
            _ => return false,
        }
        n = parent;
    }
    true
}
