//! A recursive call can reuse the current specialization, including
//! when another member of the same SCC makes the call.
//! Keep the identity of the resolved definition and the active delimiters.
//! ScriptTail.parallel requires staging before rebinding any parameter.
use super::*;

mod invoke;
mod products;
mod returned;
pub(super) use returned::Stage;
mod tree;
use crate::effect::nominal::syntax::{branch::decision::Case, script::bindings::Definition};
pub(super) use tree::Tree;

enum Target {
    Definition(Node, usize),
    Returned {
        root: usize,
        unit: bool,
        product: Option<Box<Data>>,
    },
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
    product_result: Option<products::Return>,
    depth: usize,
    pub(super) active: Vec<usize>,
    pub(super) table: Option<late::Table>,
    initial: Env,
    params: Vec<(String, usize)>,
    routed_callbacks: Vec<String>,
    fresh_callback: Option<(String, usize)>,
    products: Vec<String>,
    transferable: bool,
}

impl Driver<'_> {
    pub(in super::super) fn has_routed_tail(&self) -> bool {
        self.effects
            .tails
            .last()
            .is_some_and(|frame| !frame.routed_callbacks.is_empty() && frame.depth == self.depth)
    }

    pub(in super::super) fn function_body(
        &mut self,
        f: &Definition,
        mut local: Env,
        bound: apply::BoundAt,
        site: &Node,
    ) -> Check<Data> {
        let bound_at = bound.pc;
        if let Some(c) = &mut self.cps {
            c.enter_function(&f.body, site, bound.evidence);
        }
        let result = if !f.recursive.get() {
            self.with_call(&f.body, |d| d.scoped_expr(local, &f.body))
        } else {
            self.recursive_body(Origin::Function(f), &mut local, bound_at, site)
        };
        if let Some(c) = &mut self.cps {
            c.leave();
        }
        result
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
        let keys = match origin {
            Origin::Function(f) => f
                .inferred
                .get()
                .map(|s| s.frame_inputs(f, local))
                .unwrap_or_default(),
            Origin::Dictionary(..) => Default::default(),
        };
        // A partial application already bound before this region is an
        // input to it, even when it calls the very same definition.
        if let Some(index) = self.effects.tails.iter().rposition(|frame| {
            matches!(&frame.target, Target::Definition(active,h) if active == body && *h <= height)
                && bound_at.is_none_or(|pc| pc >= frame.entry)
        }) {
            // A pure scalar call cannot transfer control to a loop
            // or condition. Its ordinary result returns to the same
            // activation. Keep the lexical loop targets equal below.
            let pure_call = (local.condition.is_some() || local.loop_label.is_some())
                && match origin {
                    Origin::Function(f) => f.inferred.get().is_some_and(|s| {
                        matches!(
                            s.pure_result(f.params.len()),
                            Some(rows::PureResult::Scalar)
                        )
                    }),
                    Origin::Dictionary(..) => false,
                };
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
                        (
                            Data::Function(_)
                            | Data::Lambda(..)
                            | Data::Partial(_)
                            | Data::Resume(_)
                            | Data::Restricted(..),
                            value,
                        ) => value.is_none_or(|v| !products::same_capture(x, v)),
                        _ => false,
                    })
                || frame.initial.visible.exits().ne(local.visible.exits())
                || frame.initial.loop_label != local.loop_label
                || (frame.initial.condition != local.condition && !pure_call)
            {
                return Err(unsupported(site));
            }
            let entry = frame.entry;
            let fresh = frame.fresh_callback.clone();
            let tail = self.depth == frame.depth + 1
                && frame.active == self.effects.active
                && tail_position(site, body, member);
            if let Some(c) = &mut self.cps {
                c.reenter(body, tail);
            }
            let mut staged = Vec::new();
            for name in frame.routed_callbacks.clone() {
                let Some(Data::Closure(to)) = self.effects.tails[index].initial.get(&name) else {
                    return Err(unsupported(site));
                };
                let actual = local.get(&name).ok_or_else(|| unsupported(site))?.clone();
                let from = self.route_argument(*to, actual, tail.then_some(entry - 1), site)?;
                staged.push((name, from));
            }
            let frame = &self.effects.tails[index];
            if let Some((name, to)) = fresh {
                if frame.active == self.effects.active
                    && (self.depth != frame.depth + 1
                        || !self
                            .effects
                            .same_visibility(&frame.initial.visible, &local.visible))
                {
                    return Err(unsupported(site));
                }
                let Some(value @ Data::Callback(cb)) = local.get(&name) else {
                    return Err(unsupported(site));
                };
                let (_, capture) =
                    super::fresh::fresh_source(&cb.callee).ok_or_else(|| unsupported(site))?;
                if !matches!(capture.get(&name), Some(Data::Closure(from)) if *from == to) {
                    return Err(unsupported(site));
                }
                let from = self.fresh_argument(to, value.clone(), local, true, site)?;
                staged.push((name, from));
            }
            let frame = &self.effects.tails[index];
            let params = frame.arguments(local, &self.effects, site, &staged, member)?;
            if !tail {
                if frame.product_result.is_none()
                    && frame.returns.is_empty()
                    && let Origin::Function(f) = origin
                {
                    let result = self.forwarded_result(index, f, site)?;
                    self.effects.tails[index].product_result = result;
                }
                return self.invoke_recursive(index, local, params, site, pure_call);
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

        // A statically known nullary value has no payload. Open the
        // first application as an ordinary call, so case can eliminate
        // uninhabited arms before allocating registers for their fields.
        // A recursive edge still enters the usual finite frame once.
        if let Origin::Function(f) = origin
            && self.has_nullary_input(f, local)
            && !self.effects.nullary_entries.contains(body)
        {
            self.effects.nullary_entries.push(body.clone());
            let result = self.call_body(local, body);
            self.effects.nullary_entries.pop();
            return result;
        }
        let mut names: Vec<_> = local.names.keys().map(str::to_owned).collect();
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
            let hint = match origin {
                Origin::Function(f) => Some(rows::TreePort::Input(f, name)),
                Origin::Dictionary(..) => None,
            };
            let value = local.names.get_mut(name).unwrap();
            self.enter_tree(value, hint, site)?;
            if let Origin::Function(f) = origin
                && matches!(value, Data::Symbol(Tag::Enum(_), _) | Data::Variant(..))
                && !self.optional_value(value, site)
                && changes_at_a_back_edge(f, name)
            {
                self.enter_state(value, f, name, site)?;
            }
        }
        let product_result = match origin {
            Origin::Function(f) => self.recursive_result(f, local, site)?,
            Origin::Dictionary(..) => None,
        };
        let mut installations = Vec::new();
        let mut first = self.cells.len();
        let mut routed_callbacks = Vec::new();
        if let Origin::Function(f) = origin
            && let Some(routes) = self.direct_callback_routes(f, local)
            && self.route_callbacks(local, &routes, Some(&mut installations), site)?
        {
            // Prepacked alternatives must outlive every activation.
            routed_callbacks = routes.into_iter().map(|r| r.name).collect();
            first = routed_callbacks
                .iter()
                .filter_map(|name| match local.get(name) {
                    Some(Data::Closure(i)) => Some(*i),
                    _ => None,
                })
                .min()
                .ok_or_else(|| unsupported(site))?;
        }
        let table = self.prepare_thunks(local, &names, site)?;
        let fresh_callback = if let Origin::Function(f) = origin
            && let Some(plan) = self.direct_callback_wrapper(f, local)
        {
            let Some(Data::Callback(cb)) = local.names.get_mut(&plan.name) else {
                return Err(unsupported(site));
            };
            let Port::Closure(from) = self.port(cb.callee.clone(), site)? else {
                return Err(unsupported(site));
            };
            let slot = self.copy_closure(from, site)?;
            self.steps.push(Step::Set { to: slot, from });
            Rc::make_mut(cb).callee = Data::Closure(slot);
            let name = plan.name.clone();
            self.prepare_fresh(local, body, &[plan], site)?;
            Some((name, slot))
        } else {
            None
        };
        for name in names {
            let value = local.names.get_mut(&name).unwrap();
            if matches!(value, Data::Symbol(Tag::Enum(_), _) | Data::Variant(..))
                && self.optional_value(value, site)
            {
                *value = self.declare_choice(value, site)?;
            }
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
                Data::Scalar(_, e) | Data::Inferred(e, _) => {
                    let slot = self.cells.len();
                    let data = self.push(e.clone(), Event::Private);
                    *value = value
                        .scalar_tag()
                        .reentrant()
                        .prepare(member || keys.contains(&name))
                        .data(data);
                    params.push((name, slot));
                }
                Data::Sequence(_) | Data::Pending(_) => {
                    let slot = self.cells.len();
                    *value = self.snapshot(value, site)?;
                    params.push((name, slot));
                }
                Data::Closure(slot)
                    if self.effects.routed(*slot)
                        && routed_callbacks.binary_search(&name).is_ok() =>
                {
                    params.push((name, *slot));
                }
                Data::Closure(slot)
                    if fresh_callback
                        .as_ref()
                        .is_some_and(|(key, to)| key == &name && to == slot) =>
                {
                    params.push((name, *slot));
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
                Data::Tuple(_) | Data::Record(..) | Data::Columns(_) | Data::Symbol(..) => {
                    if self.prepare_product(value, &mut leaves, 0, member) {
                        products.push(name);
                    } else {
                        transferable = false;
                    }
                }
                // Static captures are reused only after checking their
                // identity and permissions at each recursive call.
                Data::Computation(_) => (),
                // A function captured from an enclosing scope reads only
                // registers below this window. The back edge compares the
                // same immutable environment, so nothing is copied.
                Data::Function(_) | Data::Lambda(..) | Data::Partial(_) => (),
                // A resumption names its delimiter, which encloses this
                // window. Calling it here emits the same code as calling
                // a captured lambda that calls it.
                Data::Resume(_) => (),
                Data::Restricted(..) if products::same_capture(value, value) => (),
                Data::Handler(spec, Some(_)) if spec.parameters.unary() && spec.queue.is_none() => {
                }
                Data::Abstract(_) if matches!(origin, Origin::Function(f) if f.erased().is_some()) =>
                    {}
                _ => transferable = false,
            }
        }
        if transferable {
            params.sort_unstable_by_key(|(_, to)| *to);
            // Probe a future recursive caller before its intervening
            // handlers exist. This address never names a user handler.
            for (tag, mask) in installations {
                self.effects
                    .installations
                    .insert(tag, (self.steps.len(), mask));
            }
            if let Some((_, slot)) = &fresh_callback {
                self.install_fresh(*slot, self.steps.len());
            }
            local.visible.push(self.steps.len());
            self.steps.push(Step::Jump(self.steps.len() + 1));
        }
        let callbacks = self.begin_tree_callbacks(local, &products, site)?;
        self.effects.tails.push(Loop {
            first,
            start: self.effects.sends.len(),
            returns: Vec::new(),
            product_result,
            target: Target::Definition(body.clone(), height),
            entry: self.steps.len(),
            depth: self.depth,
            active: self.effects.active.clone(),
            initial: local.clone(),
            transferable,
            table,
            params,
            routed_callbacks,
            fresh_callback,
            products,
        });
        let result = self.call_body(local, body).and_then(|value| {
            self.finish_tree_callbacks(callbacks, site)?;
            Ok(value)
        });
        self.end_loop(result, site)
    }

    fn optional_value(&self, value: &Data, site: &Node) -> bool {
        matches!(
            lists::row_shape(self, value, site),
            Some(lists::RowShape::Opt(_))
        )
    }

    fn direct_callback_wrapper(&self, f: &Definition, local: &Env) -> Option<rows::FreshCallback> {
        use super::super::super::expressions::strip;
        use super::super::bindings::Param;
        let declaration = f.body.parent()?.parent()?;
        let header = one(&declaration.first_child()?, K::Pattern).ok()?;
        let function_name = identifier(&header.first_child()?).ok()?;
        let annotated_scalar = f.result.as_ref().is_some_and(|result| {
            result.first_child().is_none()
                && identifier(result).is_ok_and(|name| Base::from_name(&name).is_some())
        });
        if declaration.kind() != K::BindingStatement || f.receiver.is_some() {
            return None;
        }
        let mut formal = None;
        let mut scalars = std::collections::BTreeSet::new();
        for (i, parameter) in f.params.iter().enumerate() {
            let Param::Pattern {
                node,
                optional_record: false,
                computation: false,
                ..
            } = parameter
            else {
                return None;
            };
            let head = node.first_child()?;
            if head.kind() != K::IdentifierPattern {
                return None;
            }
            let key = identifier(&head).ok()?;
            match local.get(&key)? {
                Data::Callback(cb)
                    if formal.is_none()
                        && (annotated_scalar && cb.initial_scalar_callback()
                            || cb.initial_implicit_unit_callback()
                            || cb.ordinary_callback()) =>
                {
                    formal = Some((i, key));
                }
                Data::Scalar(..) | Data::Inferred(..) => {
                    if !scalars.insert(key) {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        let (slot, formal) = formal?;
        let mut calls = self_calls(f, &function_name, false);
        let (call, args) = calls.next()?;
        if calls.next().is_some() || !fresh_call_position(&call, &f.body) {
            return None;
        }
        let arg = strip(&args[slot]).ok()?;
        // Ordinary values evaluated before the wrapper stay in the caller.
        // Leave the named wrapper itself in the nested scan so its identity,
        // adjacency to the call, and free references are still checked below.
        let (preceding, scalar_aliases, computed_scalars) = (|| {
            let statement = call.ancestors().find(|n| n.kind() == K::Statement)?;
            let block = statement.parent()?;
            if !matches!(
                block.kind(),
                K::IndentedStatementBlock | K::BracedStatementBlockExpression
            ) || block.last_child()? != statement
                || !f.body.text_range().contains_range(block.text_range())
            {
                return None;
            }
            let named = one(&arg, K::IdentifierExpression)
                .ok()
                .and_then(|n| identifier(&n).ok());
            let boundary = if named.is_some() {
                let mut prev = statement.prev_sibling()?;
                while prev.kind() == K::BlockStatementSeparator {
                    prev = prev.prev_sibling()?;
                }
                prev
            } else {
                one(&arg, K::LambdaExpression).ok()?;
                statement
            };
            ordinary_locals(block.children().take_while(|n| n != &boundary), |id| {
                id == formal
                    || id == function_name
                    || scalars.contains(id)
                    || named.as_deref() == Some(id)
            })
            .map(|locals| {
                let mut ranges = std::collections::HashSet::new();
                let mut aliases = std::collections::BTreeSet::new();
                let mut computed = std::collections::BTreeSet::new();
                for item in locals {
                    ranges.insert(item.text_range());
                    if let Some(name) = scalar_formal_alias(&item, &scalars) {
                        aliases.insert(name);
                    } else if let Some(name) = (|| {
                        let relative =
                            item.text_range().checked_sub(f.body.text_range().start())?;
                        f.inferred
                            .get()?
                            .scalar_bindings
                            .binary_search_by_key(&(relative.start(), relative.end()), |range| {
                                (range.start(), range.end())
                            })
                            .ok()?;
                        ordinary_local_name(&item)
                    })() {
                        computed.insert(name);
                    }
                }
                (ranges, aliases, computed)
            })
        })()
        .unwrap_or_default();
        let mut nested = f.body.descendants().filter(|n| match n.kind() {
            K::CaseArm => {
                !scalar_case_arm(n, &scalars)
                    && !enclosing_case(n).is_some_and(|case| {
                        super::super::control::boolean_arm_bodies(&case.block).is_some()
                    })
            }
            K::BindingStatement => !preceding.contains(&n.text_range()),
            K::CatchArm | K::LambdaExpression => true,
            _ => false,
        });
        let wrapper = nested.next()?;
        if nested.next().is_some() {
            return None;
        }
        let lambda;
        let group;
        let (captures, local_binding) = match wrapper.kind() {
            K::LambdaExpression if one(&arg, K::LambdaExpression).ok()? == wrapper => {
                if !apply::ordinary_lambda(&wrapper) {
                    return None;
                }
                lambda = self.lambda_references.get(self.link, &wrapper);
                (lambda.as_ref(), None)
            }
            K::BindingStatement => {
                use super::super::bindings::Group;
                // The complete recursive call must be the following
                // statement of the same lexical block. Do not match an
                // outer function just because it has the same spelling.
                let stmt = wrapper.parent()?;
                let mut next = stmt.next_sibling()?;
                while next.kind() == K::BlockStatementSeparator {
                    next = next.next_sibling()?;
                }
                if !next.text_range().contains_range(call.text_range()) {
                    return None;
                }
                group = Group::read(self, local.position, &wrapper).ok()?;
                let [(name, Data::Function(inner))] = group.functions.as_slice() else {
                    return None;
                };
                if name == &formal
                    || name == &function_name
                    || inner.recursive.get()
                    || !inner.clauses.is_empty()
                    || !apply::ordinary_parameter(&inner.params)
                    || identifier(&one(&arg, K::IdentifierExpression).ok()?).ok()? != *name
                {
                    return None;
                }
                (inner.references.as_slice(), Some(name.clone()))
            }
            _ => return None,
        };
        let mut extra = std::collections::BTreeSet::new();
        let mut parent = false;
        for token in captures {
            if token
                .parent()
                .is_some_and(|node| node.next_sibling().is_some_and(|n| n.kind() == K::PathTail))
            {
                continue;
            }
            if token
                .parent()
                .is_none_or(|node| node.kind() != K::IdentifierExpression)
            {
                return None;
            }
            if token.text() == formal {
                parent = true;
            } else if scalars.contains(token.text())
                || scalar_aliases.contains(token.text())
                || computed_scalars.contains(token.text())
            {
                extra.insert(token.text().to_owned());
            } else {
                return None;
            }
        }
        if !parent {
            return None;
        }
        // Scalar formals are not yet in their recursive argument slots
        // during planning. Read their live value at Make, not at entry.
        let mut captures = vec![(formal.clone(), rows::Capture::Parameter)];
        captures.extend(extra.into_iter().map(|name| {
            let shape = if computed_scalars.contains(&name) {
                rows::Capture::Scalar
            } else {
                rows::Capture::Value
            };
            (name, shape)
        }));
        Some(rows::FreshCallback {
            name: formal,
            start: wrapper.text_range().start().into(),
            local_binding,
            captures,
        })
    }

    // Match lexical forwarding on positional self-calls only. The target
    // table consists of cycles, copies and their sources. Each destination
    // has at most one non-identity predecessor across all back edges.
    fn direct_callback_routes(
        &self,
        f: &Definition,
        local: &Env,
    ) -> Option<Vec<rows::CallbackRoute>> {
        use super::super::bindings::Param;
        use std::collections::{BTreeMap, BTreeSet};
        let declaration = f.body.parent()?.parent()?;
        if declaration.kind() != K::BindingStatement {
            return None;
        }
        let header = one(&declaration.first_child()?, K::Pattern).ok()?;
        let name = identifier(&header.first_child()?).ok()?;
        let mut positions = BTreeMap::new();
        let mut roots = BTreeSet::new();
        let mut scalars = BTreeSet::new();
        let mut formals = BTreeSet::new();
        for (i, param) in f.params.iter().enumerate() {
            let Param::Pattern {
                node,
                optional_record: false,
                computation: false,
                ..
            } = param
            else {
                return None;
            };
            let head = node.first_child()?;
            if head.kind() != K::IdentifierPattern {
                return None;
            }
            let id = identifier(&head).ok()?;
            formals.insert(id.clone());
            if let Some(Data::Callback(cb)) = local.get(&id) {
                if !cb.rotating_value() || positions.insert(id, i).is_some() {
                    return None;
                }
                if let Data::Closure(slot) = cb.callee
                    && !roots.insert(self.effects.origin(slot))
                {
                    return None;
                }
            } else if matches!(local.get(&id), Some(Data::Scalar(..) | Data::Inferred(..))) {
                scalars.insert(id);
            }
        }
        if positions.len() < 2 {
            return None;
        }
        // For this exception, the temporary scope may not mention
        // the function or the callbacks being transported.
        // Record token offsets once; this also covers qualified spellings.
        let mut routed_uses = None;
        let mut subject_locals = std::collections::HashSet::new();
        if f.body.descendants().any(|n| match n.kind() {
            K::CaseExpression => {
                if let Ok(case) = Case::read(&n)
                    && let Some(block) =
                        route_subject_block(&case, self.types_at(&case.block), &self.lib.exports)
                {
                    let uses = routed_uses.get_or_insert_with(|| {
                        f.body
                            .descendants_with_tokens()
                            .filter_map(|element| element.into_token())
                            .filter(|t| {
                                t.kind() == K::Identifier
                                    && (t.text() == name || positions.contains_key(t.text()))
                            })
                            .map(|t| t.text_range().start())
                            .collect::<Vec<_>>()
                    });
                    let range = block.text_range();
                    let start = uses.partition_point(|p| *p < range.start());
                    if uses.get(start).is_none_or(|p| *p >= range.end())
                        && let Some(locals) = ordinary_locals(block.children(), |id| {
                            id == name || formals.contains(id)
                        })
                    {
                        subject_locals.extend(locals);
                    }
                }
                false
            }
            K::CaseArm => {
                !scalar_case_arm(&n, &scalars)
                    && !boolean_case_arm(&n)
                    && !enclosing_case(&n).is_some_and(|case| {
                        super::super::control::boolean_binding_arm(&case.block, self.types_at(&n))
                            .is_some_and(|(last, _)| last != n)
                    })
                    && !scalar_route_binding_arm(&n, &scalars, self.types_at(&n), |binding| {
                        binding == name
                            || f.params.iter().any(|param| {
                                let Param::Pattern { node, .. } = param else {
                                    return true;
                                };
                                node.first_child()
                                    .and_then(|head| identifier(&head).ok())
                                    .is_none_or(|formal| formal == binding)
                            })
                    })
            }
            K::BindingStatement => !subject_locals.contains(&n),
            K::LambdaExpression | K::CatchArm => true,
            _ => false,
        }) {
            return None;
        }
        let mut direct = BTreeMap::new();
        for (_, arguments) in self_calls(f, &name, true) {
            for (to, &i) in &positions {
                let from = grouped_identifier(&arguments[i])?;
                if !positions.contains_key(&from) {
                    return None;
                }
                if to != &from
                    && let Some(old) = direct.insert(to.clone(), from.clone())
                    && old != from
                {
                    return None;
                }
            }
        }
        if direct.is_empty() {
            return None;
        }
        // Include source-only slots. Every use reads the original tag
        // before any destination is written (ScriptTail.parallel).
        let names: BTreeSet<_> = direct.keys().chain(direct.values()).cloned().collect();
        Some(
            names
                .into_iter()
                .map(|name| rows::CallbackRoute {
                    direct: direct.remove(&name).into_iter().collect(),
                    name,
                    sources: Vec::new(),
                })
                .collect(),
        )
    }

    fn end_loop(&mut self, result: Check<Data>, site: &Node) -> Check<Data> {
        let frame = self.effects.tails.pop().unwrap();
        if frame.returns.is_empty() {
            if let Some(products::Return::Tree(tree)) = frame.product_result {
                let result = result?;
                if !matches!(result, Data::Never(_)) {
                    let out = tree.pack(self, result, site)?;
                    return self.open_result(out, None, site);
                }
                return Ok(result);
            }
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
    // After checking the source and its specialization, an adapter whose
    // only action is a unit call of the older protected scalar callback
    // has no observable operation or conversion of its own. Transport the
    // older callback, never the visibility of the newly created adapter.
    fn hidden_forwarder<'a>(
        &self,
        name: &str,
        slot: usize,
        original: &Callback,
        actual: &'a Callback,
        effects: &Effects,
        site: &Node,
    ) -> Option<&'a Callback> {
        if self.active.len() >= effects.active.len()
            || !effects.active.starts_with(&self.active)
            || self.fresh_callback.is_some()
            || !self.routed_callbacks.is_empty()
            || !original.same_hidden_unit_contract(actual)
        {
            return None;
        }
        let Target::Definition(body, 0) = &self.target else {
            return None;
        };
        let (wrapper, wrapper_body, captured) = match &actual.callee {
            Data::Lambda(env, lambda, 0) if unit_lambda(lambda) => {
                (lambda.clone(), lambda.last_child()?, env.as_ref())
            }
            Data::Partial(part) => {
                let (code, env) = part.unannotated_local_thunk()?;
                (code.parent()?.parent()?, code.clone(), env)
            }
            _ => return None,
        };
        let reference = wrapper_body.first_child()?;
        if wrapper_body.kind() != K::OperatorChain
            || wrapper_body.children().count() != 2
            || !bare_unit_read(&reference, name)
            || !wrapper.ancestors().any(|n| &n == body)
            || !site.ancestors().any(|n| &n == body)
        {
            return None;
        }
        if body.descendants().any(|n| match n.kind() {
            K::BindingStatement | K::LambdaExpression => n != wrapper,
            K::CaseArm | K::CatchArm | K::WithBodyTail | K::RuleItem => true,
            K::PrefixOperatorUse | K::InfixOperatorUse => {
                tokens(&n).next().is_some_and(|t| t.text() == name)
            }
            K::IdentifierExpression => {
                tokens(&n).next().is_some_and(|t| t.text() == name) && !bare_unit_read(&n, name)
            }
            _ => false,
        }) {
            return None;
        }
        if captured.loop_label.is_some()
            || captured.condition.is_some()
            || captured.marker.is_some()
            || captured.visible.exits().next().is_some()
        {
            return None;
        }
        let Data::Callback(parent) = captured.get(name)? else {
            return None;
        };
        matches!(parent.callee, Data::Closure(i) if i == slot).then_some(parent)
    }

    fn arguments(
        &self,
        local: &Env,
        effects: &Effects,
        site: &Node,
        staged: &[(String, usize)],
        member: bool,
    ) -> Check<Vec<(Data, usize)>> {
        let mut moves = self
            .params
            .iter()
            .map(|(name, to)| {
                if let Some((_, from)) = staged.iter().find(|(key, _)| key == name) {
                    return Ok((Data::Closure(*from), *to));
                }
                let arg = local.get(name).ok_or_else(|| unsupported(site))?;
                let value = match (self.initial.get(name), arg) {
                    (Some(Data::Callback(original)), Data::Callback(f)) => {
                        let f = if matches!(f.callee, Data::Closure(_)) {
                            f.as_ref()
                        } else if member {
                            return Err(unsupported(site));
                        } else {
                            self.hidden_forwarder(name, *to, original, f, effects, site)
                                .ok_or_else(|| unsupported(site))?
                        };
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
                    (
                        Some(dst @ (Data::Scalar(..) | Data::Inferred(..))),
                        Data::Scalar(..) | Data::Inferred(..),
                    ) if let Some(value) = dst.reentry(arg) => value,
                    (
                        Some(Data::Inferred(_, None) | Data::Sequence(_) | Data::Pending(_)),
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

fn bare_unit_read(reference: &Node, name: &str) -> bool {
    reference.kind() == K::IdentifierExpression
        && tokens(reference).next().is_some_and(|t| t.text() == name)
        && reference.next_sibling().is_some_and(|tail| {
            tail.kind() == K::CallTail
                && tail.first_child().is_none()
                && tail
                    .next_sibling()
                    .is_none_or(|n| n.kind() == K::InfixOperatorUse)
        })
}

pub(in super::super) fn unit_lambda(node: &Node) -> bool {
    use super::super::lambda;
    let mut parameters = lambda::parameters(node);
    let Some(lambda::Parameter::Pattern(parameter)) = parameters.next() else {
        return false;
    };
    parameters.next().is_none()
        && one(&parameter, K::ParenthesizedPattern).is_ok_and(|unit| {
            unit.first_child().is_none()
                && tokens(&unit).map(|t| t.kind()).eq([K::LParen, K::RParen])
        })
}

// These arms do not add bindings, evaluate a guard, or move a handler
// boundary. A closed recipe can read the same scalar formal as in an if.
fn grouped_identifier(chain: &Node) -> Option<String> {
    let chain = strip(chain).ok()?;
    identifier(&one(&chain, K::IdentifierExpression).ok()?).ok()
}

fn enclosing_case(arm: &Node) -> Option<Case> {
    let case = arm.parent()?.parent()?;
    if case.kind() != K::CaseExpression {
        return None;
    }
    let case = Case::read(&case).ok()?;
    case.label.is_none().then_some(case)
}

// The plan concerns callback slots in the arms, not the value or the
// effects of the scrutinee. Ordinary case lowering still evaluates and
// checks the scrutinee in the caller; this installs no condition handler.
fn boolean_case_arm(arm: &Node) -> bool {
    enclosing_case(arm)
        .is_some_and(|case| super::super::control::boolean_arms(&case.block).is_some())
}

// The compiler already executes these Boolean arms in the caller frame.
// A local must be a direct statement of the subject's own lexical block.
fn route_subject_block(
    case: &Case,
    types: &super::super::super::declarations::Scope,
    exports: &super::super::super::declarations::Scope,
) -> Option<Node> {
    let block = one(
        &strip(&case.subject).ok()?,
        K::BracedStatementBlockExpression,
    )
    .ok()?;
    if case.label.is_some()
        || !block.children().any(|n| {
            n.first_child()
                .is_some_and(|i| i.kind() == K::BindingStatement)
        })
    {
        return None;
    }
    if super::super::control::boolean_arms(&case.block).is_none() {
        let (_, binding) = super::super::control::boolean_binding_arm(&case.block, types)?;
        let (_, standard) = super::super::control::boolean_binding_arm(&case.block, exports)?;
        if binding != standard {
            return None;
        }
    }
    Some(block)
}

// Only direct, nonshadowing value steps can be left to the caller's evaluator.
fn ordinary_locals(
    statements: impl Iterator<Item = Node>,
    reserved: impl Fn(&str) -> bool,
) -> Option<Vec<Node>> {
    use super::super::bindings::{LocalStep, ValuePattern};
    let mut names = std::collections::BTreeSet::new();
    let mut bindings = Vec::new();
    for stmt in statements.filter(|n| n.kind() != K::BlockStatementSeparator) {
        let (item, pat) = match LocalStep::read(&stmt).ok()? {
            LocalStep::Expr(_) => continue,
            LocalStep::Value(item, ValuePattern::Check(pat), _) => (item, pat),
            _ => return None,
        };
        let head = pat.parent()?;
        let pattern = one(&pat, K::IdentifierPattern).ok()?;
        let id = identifier(&pattern).ok()?;
        if !tokens(&head).map(|t| t.kind()).eq([K::MyKw, K::Equals])
            || !tokens(&pattern).map(|t| t.kind()).eq([K::Identifier])
            || pattern.first_child().is_some()
            || id == "_"
            || reserved(&id)
            || !names.insert(id)
        {
            return None;
        }
        bindings.push(item);
    }
    Some(bindings)
}

// The caller has already validated this direct, immutable binding. Only
// a whole scalar formal on the RHS supplies a capture shape; Make reads
// the lexical alias itself, not a parameter slot at function entry.
fn scalar_formal_alias(
    item: &Node,
    scalars: &std::collections::BTreeSet<String>,
) -> Option<String> {
    let [_, body] = children(item, [K::BindingHeader, K::BindingBody]).ok()?;
    let rhs = grouped_identifier(&single(&body).ok()?)?;
    if !scalars.contains(&rhs) {
        return None;
    }
    ordinary_local_name(item)
}

fn ordinary_local_name(item: &Node) -> Option<String> {
    let [head, _] = children(item, [K::BindingHeader, K::BindingBody]).ok()?;
    identifier(&one(&one(&head, K::Pattern).ok()?, K::IdentifierPattern).ok()?).ok()
}

fn scalar_case_arm(arm: &Node, scalars: &std::collections::BTreeSet<String>) -> bool {
    let Ok((pat, None, _)) = super::super::control::case_arm(arm) else {
        return false;
    };
    let mut atoms = pat.children();
    let simple = match (atoms.next(), atoms.next()) {
        (Some(atom), None) => match atom.kind() {
            K::IntegerPattern => true,
            K::IdentifierPattern => identifier(&atom).as_deref() == Ok("_"),
            _ => false,
        },
        _ => false,
    };
    simple
        && enclosing_case(arm)
            .and_then(|case| grouped_identifier(&case.subject))
            .is_some_and(|name| scalars.contains(&name))
}

// Only the routing plan admits this binding. The final plain name is
// an alias for the already evaluated scalar, never a callback position.
fn scalar_route_binding_arm(
    arm: &Node,
    scalars: &std::collections::BTreeSet<String>,
    types: &super::super::super::declarations::Scope,
    reserved: impl FnOnce(&str) -> bool,
) -> bool {
    use crate::effect::nominal::syntax::branch::decision::pattern::Atom;
    let Ok((pattern, None, _)) = super::super::control::case_arm(arm) else {
        return false;
    };
    let Ok(head) = one(&pattern, K::IdentifierPattern) else {
        return false;
    };
    let Ok(Atom::Bind(binding)) = Atom::read(types, &head) else {
        return false;
    };
    if binding.is_empty() || reserved(&binding) {
        return false;
    }
    let Some(case) = enclosing_case(arm) else {
        return false;
    };
    if super::super::control::boolean_binding_arm(&case.block, types)
        .is_some_and(|(last, resolved)| last == *arm && resolved == binding)
    {
        return true;
    }
    if !grouped_identifier(&case.subject).is_some_and(|name| scalars.contains(&name)) {
        return false;
    }
    let mut arms = case
        .block
        .children()
        .filter(|n| n.kind() != K::CaseArmSeparator);
    let Some(first) = arms.next().filter(|first| first != arm) else {
        return false;
    };
    let mut before = std::iter::once(first).chain(arms).peekable();
    while let Some(previous) = before.next() {
        if previous == *arm {
            return before.peek().is_none();
        }
        let Ok((pattern, None, _)) = super::super::control::case_arm(&previous) else {
            return false;
        };
        if one(&pattern, K::IntegerPattern).is_err() {
            return false;
        }
    }
    false
}

// A complete positional self-application can use either call syntax.
// Retain its last tail for the lexical scope and continuation checks.
fn self_calls<'a>(
    f: &'a Definition,
    name: &'a str,
    grouped_ml: bool,
) -> impl Iterator<Item = (Node, Vec<Node>)> + 'a {
    f.body.descendants().filter_map(move |callee| {
        if callee.kind() != K::IdentifierExpression {
            return None;
        }
        let token = tokens(&callee).next()?;
        if token.text() != name || !f.references.contains(&token) {
            return None;
        }
        let positional = || {
            let mut args = Vec::new();
            let mut call = callee.clone();
            while args.len() < f.params.len() {
                call = call.next_sibling()?;
                match call.kind() {
                    K::CallTail => {
                        let c = super::super::apply::Arguments::read(&call).ok()?;
                        if c.named_end != 0 || c.items.is_empty() {
                            return None;
                        }
                        args.extend(c.items.into_iter().map(|(_, arg)| arg));
                    }
                    K::MlArgument => args.push(single(&call).ok()?),
                    _ => return None,
                }
            }
            (args.len() == f.params.len()).then_some((call, args))
        };
        positional().or_else(|| {
            if grouped_ml {
                grouped_self_ml(&callee, f.params.len())
            } else {
                None
            }
        })
    })
}

// A capture, or a parameter that every direct call passes on, has one tag
// for the whole recursion. Its unused arms need no registers. A cycle
// through another definition may bring any tag.
fn changes_at_a_back_edge(f: &Definition, name: &str) -> bool {
    let Some(index) = f.params.iter().position(|param| {
        matches!(param, bindings::Param::Pattern { node, .. }
            if node.first_child().is_some_and(|head| identifier(&head).is_ok_and(|key| key == name)))
    }) else {
        return false;
    };
    let function = f
        .body
        .parent()
        .and_then(|n| n.parent())
        .and_then(|n| one(&n.first_child()?, K::Pattern).ok())
        .and_then(|header| identifier(&header.first_child()?).ok());
    let Some(function) = function else {
        return true;
    };
    let mut calls = self_calls(f, &function, true).peekable();
    calls.peek().is_none()
        || calls.any(|(_, args)| grouped_identifier(&args[index]).as_deref() != Some(name))
}

// Follow the callee's groups, never the groups inside its actuals. This
// only supplies the route table; lowering still evaluates each stage at
// its original site and decides jump versus invoke independently.
fn grouped_self_ml(callee: &Node, arity: usize) -> Option<(Node, Vec<Node>)> {
    let mut operands = Vec::new();
    let mut head = callee.clone();
    let mut end = head.clone();
    let mut crossed = false;
    loop {
        if let Some(next) = end.next_sibling() {
            if next.kind() != K::MlArgument {
                return None;
            }
            operands.push(single(&next).ok()?);
            end = next;
            if operands.len() == arity {
                return (crossed && end.next_sibling().is_none()).then_some((end, operands));
            }
            continue;
        }
        let chain = end.parent()?;
        if chain.kind() != K::OperatorChain || chain.first_child().as_ref() != Some(&head) {
            return None;
        }
        let parens = chain.parent()?;
        if parens.kind() != K::ParenthesizedExpression
            || product::comma(&parens)
            || single(&parens).ok()? != chain
        {
            return None;
        }
        let outer = parens.parent()?;
        if outer.kind() != K::OperatorChain || outer.first_child().as_ref() != Some(&parens) {
            return None;
        }
        crossed |= !operands.is_empty();
        head = parens;
        end = head.clone();
    }
}

// An intervening call can introduce a handler. Check the actual
// delimiter stack when the back edge is compiled.
fn fresh_call_position(site: &Node, body: &Node) -> bool {
    if tail_position(site, body, false) {
        return true;
    }
    let Some(chain) = site.parent() else {
        return false;
    };
    if chain.kind() != K::OperatorChain
        || site
            .next_sibling()
            .is_some_and(|next| next.kind() != K::InfixOperatorUse)
    {
        return false;
    }
    let mut child = site.clone();
    for parent in chain.ancestors().take_while(|n| n != body) {
        match parent.kind() {
            // The arm shape and absence of binders are checked by the
            // wrapper planner. Follow only its body, never the subject
            // or a guard, even when an intervening call installs a handler.
            K::CaseArm if parent.last_child().as_ref() == Some(&child) => {}
            K::CaseBlock if child.kind() == K::CaseArm => {}
            K::CaseExpression if child.kind() == K::CaseBlock => {}
            K::OperatorChain
            | K::CallTail
            | K::MlArgument
            | K::Statement
            | K::IndentedStatementBlock
            | K::BracedStatementBlockExpression
            | K::IfArm
            | K::ElseArm
            | K::IfExpression => {}
            _ => return false,
        }
        child = parent;
    }
    true
}

// Only the final complete application, never an infix operand or a guard.
// Direct conditional arms and unlabelled symbol cases inherit tail position.
pub(super) fn result_position(site: &Node, body: &Node) -> bool {
    tail_position(site, body, false)
}

fn tail_position(site: &Node, body: &Node, member: bool) -> bool {
    let Some(n) = site.parent() else {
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
    tail_expression(n, body)
}

fn tail_expression(mut n: Node, body: &Node) -> bool {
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

#[cfg(test)]
#[test]
fn a_transparent_scalar_case_adds_no_guard_or_binding() {
    let scalars = std::collections::BTreeSet::from(["n".into()]);
    let prelude = Prelude::standard().unwrap();
    for (source, allowed) in [
        ("case n: 0 -> 1", true),
        ("case n: _ -> 1", true),
        ("case ((n)): _ -> 1", true),
        ("case (n,): _ -> 1", false),
        ("case (n + 1): _ -> 1", false),
        ("case (other): _ -> 1", false),
        ("case n: f -> f", false),
        ("case n: _ if ask::get() -> 1", false),
        ("case ask::get(): _ -> 1", false),
        ("case other: _ -> 1", false),
    ] {
        let root = prelude.parse(source.into()).unwrap();
        let arm = root.descendants().find(|n| n.kind() == K::CaseArm).unwrap();
        assert_eq!(scalar_case_arm(&arm, &scalars), allowed, "{source}");
    }
}

#[cfg(test)]
#[test]
fn routing_aliases_only_a_final_plain_binding_after_integer_arms() {
    let scalars = std::collections::BTreeSet::from(["n".into()]);
    let prelude = Prelude::standard().unwrap();
    for (source, allowed) in [
        ("case n: 0 -> 1, remaining -> remaining", true),
        ("case ((n)): 0 -> 1, 1 -> 2, remaining -> remaining", true),
        ("case n: remaining -> remaining", false),
        ("case n: 0 -> 1, n -> n", false),
        ("case n: 0 -> 1, f -> 0", false),
        ("case n: 0 -> 1, go -> 0", false),
        ("case n: 0 -> 1, _ -> 0", false),
        ("case n: 0 -> 1, true -> 0", false),
        ("case n: remaining -> remaining, 0 -> 1", false),
        ("case n: 0 if ready -> 1, remaining -> remaining", false),
        ("case n: 0 -> 1, remaining if ready -> remaining", false),
        ("case n: _ -> 1, remaining -> remaining", false),
        ("case n + 1: 0 -> 1, remaining -> remaining", false),
        ("case 'loop n: 0 -> 1, remaining -> remaining", false),
    ] {
        let root = prelude.parse(source.into()).unwrap();
        assert_eq!(
            root.descendants()
                .filter(|n| n.kind() == K::CaseArm)
                .any(|arm| {
                    scalar_route_binding_arm(&arm, &scalars, &prelude.exports, |name| {
                        matches!(name, "n" | "f" | "g" | "go")
                    })
                }),
            allowed,
            "{source}"
        );
    }
}

#[cfg(test)]
#[test]
fn a_boolean_route_plan_requires_an_ordinary_binding_free_pair() {
    let prelude = Prelude::standard().unwrap();
    for (source, allowed) in [
        ("case n == 0: true -> 1, false -> 0", true),
        ("case n == 0: true -> 1, _ -> 0", true),
        ("case n == 0: false -> 1, _ -> 0", true),
        ("case n == 0: _ -> 1, false -> 0", false),
        ("case n == 0: true -> 1, _ -> 0, false -> 2", false),
        ("case n == 0: true -> 1, _ if ready -> 0", false),
        ("case 'loop n == 0: true -> 1, false -> 0", false),
        ("case n == 0: true if ready -> 1, false -> 0", false),
        ("case n == 0: true -> 1, other -> 0", false),
        ("case n == 0: true -> 1, true -> 0", false),
        ("case n == 0: true -> 1", false),
    ] {
        let root = prelude.parse(source.into()).unwrap();
        let arm = root.descendants().find(|n| n.kind() == K::CaseArm).unwrap();
        assert_eq!(boolean_case_arm(&arm), allowed, "{source}");
    }
}

#[cfg(test)]
#[test]
fn a_wrapped_recursive_call_must_be_inside_the_case_result() {
    let prelude = Prelude::standard().unwrap();
    for (source, allowed) in [
        ("case test: true -> 0, false -> run(go(1))", true),
        ("case run(go(1)): true -> 0, false -> 1", false),
        ("case n: 0 if run(go(1)) -> 0, _ -> 1", false),
    ] {
        let root = prelude.parse(source.into()).unwrap();
        let case = root
            .descendants()
            .find(|n| n.kind() == K::CaseExpression)
            .unwrap();
        let call = case
            .descendants()
            .find(|n| n.kind() == K::IdentifierExpression && identifier(n).as_deref() == Ok("go"))
            .unwrap()
            .next_sibling()
            .unwrap();
        assert_eq!(fresh_call_position(&call, &case), allowed, "{source}");
    }
}
