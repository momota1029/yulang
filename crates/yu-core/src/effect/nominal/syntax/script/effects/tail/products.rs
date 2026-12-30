//! Flatten a product parameter once. The body sees the original layout,
//! with private cells at scalar leaves. At a back edge, pair the layouts
//! and add all leaf moves to the same parallel copy as ordinary arguments.
use super::*;
use crate::effect::nominal::syntax::script::lists;

impl Driver<'_> {
    pub(super) fn tree_argument(&mut self, value: &mut Data, site: &Node) -> Check<bool> {
        let from = match value {
            Data::Variant(i, _) => *i,
            Data::Packed(xs) => xs.array,
            _ => return Ok(false),
        };
        if !self.effects.trees.contains_key(&self.effects.origin(from))
            && !self.optional_value(value, site)
            && !self.selected_symbol(value)
        {
            return Ok(false);
        }
        let to = self.copy_closure(from, site)?;
        self.steps.push(Step::Set { to, from });
        match value {
            Data::Variant(i, _) => *i = to,
            Data::Packed(xs) => {
                let xs = Rc::make_mut(xs);
                xs.array = to;
                for slot in [&mut xs.lo, &mut xs.hi] {
                    let next = self.cells.len();
                    self.push(Expr::Read(*slot + 1), Event::Private);
                    *slot = next;
                }
            }
            _ => unreachable!(),
        }
        Ok(true)
    }
    // A structural tag selected at run time lists only the tags of its
    // sources. The same table can be passed on, but not a new tag.
    pub(super) fn selected_symbol(&self, value: &Data) -> bool {
        matches!(value, Data::Variant(..))
            && self.all_tags(value, |tag| matches!(tag, Tag::Symbol(_)))
            && !self.enum_cases(value).any(carries_function)
    }

    pub(super) fn prepare_product(
        &mut self,
        value: &mut Data,
        left: &mut usize,
        depth: usize,
        fixed: bool,
    ) -> bool {
        // As with public types, do not expand a shared value exponentially.
        if *left == 0 || depth > PRODUCT_DEPTH {
            return false;
        }
        *left -= 1;
        let symbol = self.selected_symbol(value);
        match value {
            Data::Variant(i, vis) if self.data_tree(*i).is_some() || symbol => {
                let to = self.opaque(Kind::Closure);
                self.effects.origins.insert(to, self.effects.origin(*i));
                self.steps.push(Step::Set { to, from: *i });
                *value = Data::Variant(to, vis.clone());
                true
            }
            Data::Record(_, fields) => {
                let mut entries: Vec<_> = Rc::make_mut(fields).iter_mut().collect();
                entries.sort_unstable_by_key(|(key, _)| *key);
                entries
                    .into_iter()
                    .all(|(_, item)| self.prepare_product(item, left, depth + 1, fixed))
            }
            Data::Tuple(items) => Rc::make_mut(items)
                .iter_mut()
                .all(|item| self.prepare_product(item, left, depth + 1, fixed)),
            Data::Pending(i) => {
                *value = self.delayed_copy(*i);
                true
            }
            Data::Sequence(i) => {
                *value = Data::Sequence(self.copy_list(*i));
                true
            }
            Data::Columns(cols) => {
                for slot in Rc::make_mut(&mut cols.slots) {
                    *slot = self.copy_list(*slot);
                }
                true
            }
            Data::Inferred(e, _) | Data::Scalar(_, e) => {
                let slot = self.push(e.clone(), Event::Private);
                *value = value.scalar_tag().reentrant().prepare(fixed).data(slot);
                true
            }
            // A tag known from the source is not a register. Only its
            // payload moves, and the back edge must bring the same tag.
            Data::Symbol(_, None) => true,
            Data::Symbol(_, Some(item)) => {
                self.prepare_product(Rc::make_mut(item), left, depth + 1, fixed)
            }
            Data::Callback(_) | Data::Function(_) | Data::Partial(_) => true,
            _ => false,
        }
    }
}

pub(super) fn carries_function(value: &Data) -> bool {
    match value {
        Data::Symbol(_, Some(x)) => carries_function(x),
        Data::Tuple(xs) => xs.iter().any(carries_function),
        Data::Record(_, xs) => xs.values().any(carries_function),
        value => value.callable(),
    }
}

// Only reuse a static callback when this is the very same capture.
// Comparing just the source body would mix distinct environments.
pub(super) fn same_capture(a: &Data, b: &Data) -> bool {
    match (a, b) {
        (Data::Function(a), Data::Function(b)) => Rc::ptr_eq(a, b),
        (Data::Partial(a), Data::Partial(b)) => Rc::ptr_eq(a, b),
        (Data::Resume(a), Data::Resume(b)) => Rc::ptr_eq(a, b),
        (Data::Lambda(a, x, i), Data::Lambda(b, y, j)) => Rc::ptr_eq(a, b) && x == y && i == j,
        (Data::Restricted(i, a), Data::Restricted(j, b)) => i == j && same_capture(a, b),
        _ => false,
    }
}

pub(super) fn collect(
    initial: &Data,
    actual: &Data,
    local: &Env,
    effects: &Effects,
    moves: &mut Vec<(Data, usize)>,
) -> bool {
    match (initial, actual) {
        (Data::Variant(a, vis), Data::Variant(b, other))
            if effects.origin(*a) == effects.origin(*b) =>
        {
            if !same_protection(vis, other, local, effects) {
                return false;
            }
            moves.push((Data::Closure(*b), *a));
            true
        }
        (Data::Packed(a), Data::Packed(b))
            if a.entry == b.entry && effects.origin(a.array) == effects.origin(b.array) =>
        {
            if !same_protection(&a.origin, &b.origin, local, effects) {
                return false;
            }
            moves.push((Data::Closure(b.array), a.array));
            for (from, to) in [(b.lo, a.lo), (b.hi, a.hi)] {
                moves.push((Data::Scalar(Base::Int, Expr::Read(from + 1)), to));
            }
            true
        }
        (Data::Tuple(a), Data::Tuple(b)) => {
            a.len() == b.len()
                && a.iter()
                    .zip(b.iter())
                    .all(|(x, y)| collect(x, y, local, effects, moves))
        }
        (Data::Symbol(s, None), Data::Symbol(t, None)) => s == t,
        (Data::Symbol(s, Some(a)), Data::Symbol(t, Some(b))) if s == t => {
            collect(a, b, local, effects, moves)
        }
        (Data::Record(owner, a), Data::Record(other, b)) if owner == other => {
            a.len() == b.len()
                && a.iter().all(|(key, x)| {
                    b.get(key)
                        .is_some_and(|y| collect(x, y, local, effects, moves))
                })
        }
        (
            Data::Scalar(_, Expr::Read(i)) | Data::Inferred(Expr::Read(i), _),
            Data::Inferred(..) | Data::Scalar(..),
        ) => initial
            .reentry(actual)
            .is_some_and(|value| collect_scalar(*i, &value, moves)),
        (Data::Inferred(Expr::Read(i), None), Data::Pending(_)) => {
            collect_scalar(*i, actual, moves)
        }
        (
            Data::Pending(to),
            Data::Scalar(..) | Data::Inferred(..) | Data::Sequence(_) | Data::Pending(_),
        )
        | (Data::Sequence(to), Data::Sequence(_) | Data::Pending(_)) => {
            moves.push((actual.clone(), *to));
            true
        }
        (Data::Columns(a), Data::Columns(b)) if a.shape == b.shape => {
            moves.extend(
                a.iter()
                    .zip(b.iter())
                    .map(|(&to, &from)| (Data::Sequence(from), to)),
            );
            true
        }
        (Data::Callback(a), Data::Callback(b)) => {
            same_capture(&a.callee, &b.callee) && a.interchangeable(b, local, effects)
        }
        _ => same_capture(initial, actual),
    }
}

fn same_protection(
    a: &Option<Rc<PacketOrigin>>,
    b: &Option<Rc<PacketOrigin>>,
    local: &Env,
    effects: &Effects,
) -> bool {
    effects.same_visibility(
        a.as_deref().map_or(&local.visible, |p| &p.visible),
        b.as_deref().map_or(&local.visible, |p| &p.visible),
    )
}

fn collect_scalar(i: usize, actual: &Data, moves: &mut Vec<(Data, usize)>) -> bool {
    // Expr::Read includes the implicit argument at index zero.
    let Some(slot) = i.checked_sub(1) else {
        return false;
    };
    moves.push((actual.clone(), slot));
    true
}

// One recipe on both sides of a recursive return. Each activation
// fills its own staging slots and publishes an immutable packet. A
// resumed caller opens the packet only after its registers are restored.
#[derive(Clone)]
pub(super) enum Return {
    Product {
        recipe: Rc<[escape::Alternative]>,
        staging: Data,
        packet: bool,
    },
    Tree(Rc<Tree>),
    // A call can capture its predecessor before the body has supplied
    // the complete table. The seed names that table across activations.
    Function {
        seed: usize,
        signature: rows::ReturnedSignature,
    },
}

impl Driver<'_> {
    pub(super) fn recursive_result(
        &mut self,
        f: &Definition,
        local: &mut Env,
        site: &Node,
    ) -> Check<Option<Return>> {
        if let Some(plan) = self.tree_result(f, local, site)? {
            return Ok(Some(plan));
        }
        // A method scheme starts with the receiver, which is absent
        // from the explicit parameter list.
        let inputs = f.params.len() + usize::from(f.receiver.is_some());
        if let Some(signature) = f.inferred.get().and_then(|s| s.returned_signature(inputs)) {
            let seed = self.opaque(crate::recursive::branch::handlers::Kind::Closure);
            self.effects.closures.insert(seed, Rc::new([]));
            return Ok(Some(Return::Function { seed, signature }));
        }
        let staging = if f
            .inferred
            .get()
            .is_some_and(|scheme| scheme.returns_any_list(inputs))
        {
            // RecursivePackets.least. Forwarding a previous return
            // contributes no new recipes to the result table.
            self.boxed_list_cell(
                &Data::List(lists::Items::accumulator()),
                rows::AnyPosition::Item,
                site,
            )?
        } else if let Some(value) = self.result_staging(f, local, site) {
            value?
        } else {
            return Ok(None);
        };
        let recipe = Rc::from([self.recipe(staging.clone(), site)?]);
        Ok(Some(Return::Product {
            recipe,
            staging,
            packet: false,
        }))
    }

    // MutualReturns.productive. A back edge can reach a forwarding
    // definition before its first concrete return has been visited. Only
    // a call that needs a return port requires this second layout query.
    pub(super) fn forwarded_result(
        &mut self,
        index: usize,
        f: &Definition,
        site: &Node,
    ) -> Check<Option<Return>> {
        if let Some(row) = self.recursive_row(f, &self.effects.tails[index].initial) {
            let staging = self.item_slots(&row, site)?;
            return Ok(Some(Return::Product {
                recipe: Rc::from([self.recipe(staging.clone(), site)?]),
                staging,
                packet: true,
            }));
        }
        self.sum_result(index, f, site)
    }

    // RecursiveColumns.run_eq. Every Invoke needs the return lanes
    // before the first concatenation in the body, even for [].
    fn result_staging(
        &mut self,
        f: &Definition,
        local: &mut Env,
        site: &Node,
    ) -> Option<Check<Data>> {
        let seed = f.inferred.get()?.result_input(f);
        if let Some(name) = &seed {
            match local.get(name)? {
                Data::Tuple(t) if t.is_empty() => return Some(Ok(Data::unit())),
                Data::Columns(cols) => {
                    return Some(
                        self.item_slots(&lists::RowShape::List(Rc::new(cols.shape.clone())), site),
                    );
                }
                Data::Sequence(i) if self.general_empty(*i) => (),
                _ => return None,
            }
        }
        let shape = self.recursive_columns(f, local, seed.as_deref())?;
        if shape == lists::RowShape::Leaf {
            return None;
        }
        if !self.column_layout(&shape) {
            return Some(self.boxed_list_cell(
                &Data::List(lists::Items::accumulator()),
                rows::AnyPosition::Alternatives(None),
                site,
            ));
        }
        if let Some(name) = seed {
            *local.names.get_mut(&name)? = self.empty_columns(shape.clone());
        }
        // EmptyColumns.Returned.every_iff. Only the initial argument
        // is empty. A recursive reply can contain any number of rows.
        Some(self.item_slots(&lists::RowShape::List(Rc::new(shape)), site))
    }

    pub(in super::super::super) fn recursive_product(
        &mut self,
        site: &Node,
        fields: &[Data],
    ) -> Check<()> {
        let Some(frame) = self.effects.tails.last() else {
            return Ok(());
        };
        let Target::Definition(body, _) = &frame.target else {
            return Ok(());
        };
        if !frame.transferable
            || !frame.returns.is_empty()
            || frame.product_result.is_some()
            || fields.is_empty()
            || !fields.iter().all(|v| {
                matches!(
                    v,
                    Data::Scalar(..) | Data::Inferred(..) | Data::Pending(_) | Data::Sequence(_)
                )
            })
        {
            return Ok(());
        }
        // Only an if returning directly from this definition can fix
        // the arity. An operand or a nested callback has its own result.
        let mut cursor = site.clone();
        while &cursor != body {
            let Some(parent) = cursor.parent() else {
                return Ok(());
            };
            if !matches!(
                parent.kind(),
                K::OperatorChain
                    | K::Statement
                    | K::IndentedStatementBlock
                    | K::BracedStatementBlockExpression
            ) || parent
                .children()
                .any(|n| n != cursor && n.kind() != K::BlockStatementSeparator)
            {
                return Ok(());
            }
            cursor = parent;
        }
        let product = self.tuple_result(fields.len(), site)?;
        self.effects.tails.last_mut().unwrap().product_result = Some(product);
        Ok(())
    }

    pub(super) fn tuple_result(&mut self, width: usize, site: &Node) -> Check<Return> {
        let staging = Data::Tuple(
            (0..width)
                .map(|_| Data::Pending(self.pending(lists::center(&[]))))
                .collect(),
        );
        let recipe = Rc::from([self.recipe(staging.clone(), site)?]);
        Ok(Return::Product {
            recipe,
            staging,
            packet: false,
        })
    }
}

impl Return {
    pub(super) fn port(&self, d: &mut Driver<'_>, site: &Node) -> Check<Port> {
        match self {
            Self::Product { recipe, .. } => Ok(Self::product_port(d, recipe)),
            Self::Tree(tree) => Ok(tree.port(d)),
            Self::Function { seed, signature } => {
                // Only a real recursive invocation can contribute new
                // callers to the final set of returned closures.
                d.effects
                    .returns
                    .open_function(*seed, signature.clone(), site)?;
                let slot = d.opaque(crate::recursive::branch::handlers::Kind::Closure);
                d.effects.origins.insert(slot, *seed);
                Ok(Port::Closure(slot))
            }
        }
    }

    fn product_port(d: &mut Driver<'_>, recipe: &Rc<[escape::Alternative]>) -> Port {
        let slot = d.opaque(crate::recursive::branch::handlers::Kind::Closure);
        d.effects.closures.insert(slot, recipe.clone());
        Port::Product(slot)
    }

    pub(super) fn pack(
        self,
        d: &mut Driver<'_>,
        result: Data,
        site: &Node,
    ) -> Check<(Port, Vec<usize>)> {
        use crate::recursive::branch::handlers::Closing;
        let (recipe, staging) = match &self {
            Self::Product {
                recipe, staging, ..
            } => (recipe, staging),
            Self::Tree(tree) => return Ok((tree.pack(d, result, site)?, Vec::new())),
            Self::Function { seed, .. } => {
                let out = d.port(result, site)?;
                let Port::Closure(slot) = out else {
                    return Err(unsupported(site));
                };
                let root = d.effects.origin(slot);
                let weak = d.complete_returns(*seed, root, site)?;
                return Ok((out, weak));
            }
        };
        if let Data::Segments(parts) = staging {
            d.write_boxed_list(parts, None, result, site)?;
        } else if matches!(self, Self::Product { packet: true, .. }) {
            d.write_packet(staging, result, site)?;
        } else {
            d.write(staging, result, site)?;
        }
        let port = Self::product_port(d, recipe);
        d.emit_control(Control::Closing(Closing::Make {
            tag: recipe[0].tag,
            to: port.slot().unwrap(),
        }));
        Ok((port, Vec::new()))
    }
}
