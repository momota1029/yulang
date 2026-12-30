//! Defunctionalize values returned by handler arms. The VM keeps a tag
//! and frozen slots. Only the compiler needs the typed code alternatives.
use super::*;
use crate::recursive::branch::handlers::{Closing, Source};

mod records;

#[derive(Clone)]
pub(super) struct Alternative {
    pub(super) tag: usize,
    pub(super) other: Vec<usize>,
    pub(super) body: Data,
}

impl Effects {
    // Static alternatives of the stored function. No dispatch or
    // loading of the frozen slots is needed for a latent row check.
    pub(in super::super) fn closure_bodies(
        &self,
        slot: usize,
    ) -> Option<impl Iterator<Item = &Data>> {
        Some(
            self.closures
                .get(&self.origin(slot))?
                .iter()
                .map(|case| &case.body),
        )
    }
}

impl Driver<'_> {
    // The merge point can also be inside a tuple or a chain of case
    // guards. Only the selected branch has initialized its payload.
    // Reuse the saved test without re-evaluating either expression.
    pub(in super::super) fn join_boxed(
        &mut self,
        branch: usize,
        yes: Data,
        no: Data,
        site: &Node,
    ) -> Check<Data> {
        let tree = self.record_join(&yes, &no, site)?;
        self.join_packed(branch, yes, no, site, &|d, v| match &tree {
            Some(tree) => tree.pack(d, v, site),
            None => d.port(v, site),
        })
    }

    // Script union values. The representations differ, so keep the member
    // the selected branch produced and forget nothing about it.
    pub(in super::super) fn join_choice(
        &mut self,
        branch: usize,
        yes: Data,
        no: Data,
        site: &Node,
    ) -> Check<Data> {
        self.join_packed(branch, yes, no, site, &|d, v| d.choice_port(v, site))
    }

    // An invariant list of any need not have a common physical layout.
    // Freeze only the selected list, retaining its own column registers.
    pub(in super::super) fn choose_list(
        &mut self,
        branch: usize,
        yes: Data,
        no: Data,
        site: &Node,
    ) -> Check<Data> {
        self.join_packed(branch, yes, no, site, &|d, mut value| {
            let layout = Self::layout_at(None, &mut value, site)?;
            Ok(Port::Choice(d.pack_value(value, layout)))
        })
    }

    pub(in super::super) fn choice_value(&mut self, value: Data, site: &Node) -> Check<Data> {
        Ok(self.choice_port(value, site)?.data(None))
    }

    fn choice_port(&mut self, value: Data, site: &Node) -> Check<Port> {
        if matches!(&value, Data::Tuple(xs) if xs.is_empty()) {
            return Ok(Port::Choice(self.pack_value(value, Vec::new())));
        }
        // Keep a structural list together with all its registers and
        // captured environments, without calling any of its items.
        if matches!(value, Data::List(_) | Data::Segments(_)) {
            let Port::Closure(i) = self.close_value(value, site)? else {
                return Err(mismatch(site));
            };
            return Ok(Port::Choice(i));
        }
        let port = self.port(value, site)?;
        let mut member = match port {
            // The table of a packed product already names its members.
            Port::Product(i) | Port::Choice(i) => return Ok(Port::Choice(i)),
            Port::Scalar(..) | Port::Sequence(_) | Port::Closure(_) | Port::Variant(_) => {
                port.data(None)
            }
            Port::Unit | Port::Pending(_) | Port::Never => return Err(mismatch(site)),
        };
        let layout = Self::layout_at(None, &mut member, site)?;
        Ok(Port::Choice(self.pack_value(member, layout)))
    }

    fn join_packed(
        &mut self,
        branch: usize,
        yes: Data,
        no: Data,
        site: &Node,
        pack: &dyn Fn(&mut Self, Data) -> Check<Port>,
    ) -> Check<Data> {
        let Step::Unless { test, .. } = self.steps[branch] else {
            return Err(unsupported(site));
        };
        let gate = self.steps.len();
        self.steps.push(Step::Unless {
            test,
            target: usize::MAX,
        });
        let left = pack(self, yes)?;
        let a = self.steps.len();
        self.steps.push(Step::Set {
            to: usize::MAX,
            from: left.slot().ok_or_else(|| mismatch(site))?,
        });
        let skip = self.steps.len();
        self.steps.push(Step::Jump(usize::MAX));
        self.patch(gate);
        let right = pack(self, no)?;
        let out = self.join_closures(&[left, right], site)?;
        let to = out.slot().ok_or_else(|| mismatch(site))?;
        self.steps.push(Step::Set {
            to,
            from: right.slot().ok_or_else(|| mismatch(site))?,
        });
        self.patch(skip);
        let Step::Set { to: dest, .. } = &mut self.steps[a] else {
            unreachable!()
        };
        *dest = to;
        Ok(out.data(None))
    }

    // Each producer is reached either by fallthrough of the final
    // arm or by that arm's existing jump; none executes another arm.
    pub(in super::super) fn join_produced_closures(
        &mut self,
        producers: Vec<(Option<usize>, Data)>,
        site: &Node,
    ) -> Check<Data> {
        // An indexed selection can have the same heterogeneous members
        // as a branch join. Pack all alternatives under the same kind.
        let choice = producers
            .first()
            .is_some_and(|(_, first)| producers.iter().any(|(_, value)| first.needs_choice(value)));
        self.join_produced(producers, site, choice)
    }

    pub(in super::super) fn join_produced_choices(
        &mut self,
        producers: Vec<(Option<usize>, Data)>,
        site: &Node,
    ) -> Check<Data> {
        self.join_produced(producers, site, true)
    }

    fn join_produced(
        &mut self,
        producers: Vec<(Option<usize>, Data)>,
        site: &Node,
        choice: bool,
    ) -> Check<Data> {
        let mut arms = Vec::with_capacity(producers.len());
        let mut transfers = Vec::with_capacity(producers.len());
        for (incoming, value) in producers {
            if let Some(incoming) = incoming {
                self.patch(incoming);
            }
            let arm = if choice {
                self.choice_port(value, site)?
            } else {
                self.port(value, site)?
            };
            let from = arm.slot().ok_or_else(|| mismatch(site))?;
            arms.push(arm);
            let set = self.steps.len();
            self.steps.push(Step::Set {
                to: usize::MAX,
                from,
            });
            let skip = self.steps.len();
            self.steps.push(Step::Jump(usize::MAX));
            transfers.push((set, skip));
        }
        let out = self.join_closures(&arms, site)?;
        let slot = out.slot().ok_or_else(|| mismatch(site))?;
        for (set, skip) in transfers {
            let Step::Set { to, .. } = &mut self.steps[set] else {
                unreachable!()
            };
            *to = slot;
            self.patch(skip);
        }
        // Restore a selected product before projecting its fields. Each
        // field then uses the same join as the corresponding branch arms.
        self.open_result(out, None, site)
    }

    pub(super) fn opaque(&mut self, kind: Kind) -> usize {
        let i = self.transfer_cell(Expr::Literal(Value::Bit(false)));
        self.publish[i] = Event::Opaque(kind);
        i
    }

    // Return sites that supply different functions at the same
    // payload position share one field representation.
    pub(super) fn box_functions(&mut self, value: &mut Data, site: &Node) -> Check<()> {
        match value {
            Data::Symbol(_, Some(v)) => self.box_functions(Rc::make_mut(v), site)?,
            Data::Tuple(_) | Data::Constructor(..) => {
                for v in value.elements_mut() {
                    self.box_functions(v, site)?;
                }
            }
            Data::Closure(_) => (),
            v if v.dispatchable() => *v = self.close_value(v.clone(), site)?.data(None),
            _ => (),
        }
        Ok(())
    }

    pub(super) fn capture_layout(value: &mut Data, site: &Node) -> Check<Vec<Source>> {
        Self::layout_at(None, value, site)
    }

    // Inverse of capture_layout for a data constructor. This recovers
    // the slots for a nested choice or for Make, without reading them.
    pub(super) fn choice_template(&self, arm: &Alternative, site: &Node) -> Check<Data> {
        let Some(Step::Handler(op)) = self.steps.get(arm.tag) else {
            return Err(unsupported(site));
        };
        let Control::Closing(Closing::Recipe { layout } | Closing::Pack { layout, .. }) =
            op.as_ref()
        else {
            return Err(unsupported(site));
        };
        let mut body = arm.body.clone();
        let mut invalid = false;
        relocate(&mut body, site, &mut |s| {
            if let Source::Cell(i) = s
                && let Some(Source::Cell(at)) = layout.get(i)
            {
                return *at;
            }
            invalid = true;
            0
        })?;
        if invalid {
            return Err(unsupported(site));
        }
        Ok(body)
    }

    fn layout_at(pack: Option<&mut Self>, value: &mut Data, site: &Node) -> Check<Vec<Source>> {
        let mut indices = HashMap::new();
        let mut layout = Vec::new();
        relocate_product(pack, value, site, &mut |s| {
            *indices.entry(s).or_insert_with(|| {
                layout.push(s);
                layout.len() - 1
            })
        })?;
        Ok(layout)
    }

    // A host reads a fixed sequence of fields. Two positions may refer
    // to one register (e.g. a header value also sent as the HTTP body).
    // Keep both positions. Closing an ordinary continuation still interns
    // its environment with layout_at.
    pub(super) fn close_host_packet(&mut self, mut value: Data, site: &Node) -> Check<Port> {
        let mut layout = Vec::new();
        relocate_product(Some(self), &mut value, site, &mut |source| {
            layout.push(source);
            layout.len() - 1
        })?;
        Ok(Port::Variant(self.pack_value(value, layout)))
    }

    pub(super) fn close_value(&mut self, mut value: Data, site: &Node) -> Check<Port> {
        let symbol = matches!(value, Data::Symbol(..));
        #[cfg(test)]
        let before = if matches!(value, Data::Record(Some(_), _)) {
            self.attached.recipe(&value)
        } else {
            None
        };
        let pack = matches!(value, Data::Record(..) | Data::Tuple(_)).then_some(&mut *self);
        let layout = Self::layout_at(pack, &mut value, site)?;
        #[cfg(test)]
        if let Some(before) = before {
            self.report_packet(before, &value, &layout);
        }
        let to = self.pack_value(value, layout);
        Ok(if symbol {
            Port::Variant(to)
        } else {
            Port::Closure(to)
        })
    }

    fn pack_value(&mut self, value: Data, layout: Vec<Source>) -> usize {
        let to = self.opaque(Kind::Closure);
        let tag = self.steps.len();
        self.emit_control(Control::Closing(Closing::Pack { layout, to }));
        self.effects.closures.insert(
            to,
            Rc::from([Alternative {
                tag,
                other: Vec::new(),
                body: value,
            }]),
        );
        to
    }

    // A mutable location owns its own set of dispatch alternatives.
    // Reading snapshots both the selected closure and its current table.
    pub(in super::super) fn write_function(
        &mut self,
        to: usize,
        value: Data,
        site: &Node,
    ) -> Check<()> {
        let Port::Closure(from) = self.port(value, site)? else {
            return Err(mismatch(site));
        };
        if !self.function_loop(to, Some(from), site)? && !self.effects.accepts_callback(to, from) {
            // Widen only in straight-line code. A jump back to a dispatch
            // already emitted for the old alternatives would miss the new tag.
            if !self.effects.tails.is_empty()
                || !self.effects.active.is_empty()
                || self.labels.iter().any(|r| !r.closed)
            {
                return Err(unsupported(site));
            }
            let Port::Closure(joined) =
                self.join_closures(&[Port::Closure(to), Port::Closure(from)], site)?
            else {
                return Err(mismatch(site));
            };
            self.effects.origins.insert(to, joined);
        }
        self.steps.push(Step::Set { to, from });
        Ok(())
    }

    pub(in super::super) fn snapshot_function(&mut self, value: &Data, site: &Node) -> Check<Data> {
        let Port::Closure(from) = self.port(value.clone(), site)? else {
            return Err(unsupported(site));
        };
        self.function_loop(from, None, site)?;
        let to = self.copy_closure(from, site)?;
        self.steps.push(Step::Set { to, from });
        Ok(Data::Closure(to))
    }

    pub(super) fn copy_closure(&mut self, from: usize, site: &Node) -> Check<usize> {
        let root = self.effects.origin(from);
        if !self.effects.closures.contains_key(&root) {
            return Err(unsupported(site));
        }
        let to = self.opaque(Kind::Closure);
        self.effects.origins.insert(to, root);
        Ok(to)
    }

    // ScriptPacket.restore. Unlike a tagged sum, a product is projected
    // as soon as it crosses the one-slot handler interface.
    pub(super) fn open_result(&mut self, value: Port, ty: Option<Ty>, site: &Node) -> Check<Data> {
        if let Port::Product(from) = value {
            self.dispatch(from, site, |_, value| Ok(value))
        } else {
            Ok(value.data(ty))
        }
    }

    pub(super) fn column_shape(&self, value: Port) -> Option<lists::RowShape> {
        let Port::Product(slot) = value else {
            return None;
        };
        let cases = self.effects.closures.get(&self.effects.origin(slot))?;
        let Data::Columns(xs) = &cases.first()?.body else {
            return None;
        };
        Some(xs.shape.clone())
    }

    pub(super) fn join_closures(&mut self, values: &[Port], site: &Node) -> Check<Port> {
        let first = values.first().ok_or_else(|| mismatch(site))?;
        if let Port::Variant(slot) = first
            && let root = self.effects.origin(*slot)
            && self.effects.trees.contains_key(&root)
            && values
                .iter()
                .all(|p| matches!(p, Port::Variant(i) if self.effects.origin(*i) == root))
        {
            return self.copy_closure(*slot, site).map(Port::Variant);
        }
        let mut all = std::collections::BTreeMap::new();
        let mut empty = HashMap::new();
        for p in values {
            if std::mem::discriminant(p) != std::mem::discriminant(first) {
                return Err(mismatch(site));
            }
            let (Port::Closure(i) | Port::Variant(i) | Port::Product(i) | Port::Choice(i)) = p
            else {
                return Err(mismatch(site));
            };
            let variants = self
                .effects
                .closures
                .get(&self.effects.origin(*i))
                .ok_or_else(|| unsupported(site))?;
            for v in variants.iter() {
                let tag = if let Data::Symbol(label, None) = &v.body {
                    *empty.entry(label.clone()).or_insert(v.tag)
                } else {
                    v.tag
                };
                let entry = all.entry(tag).or_insert_with(|| v.clone());
                if entry.tag != v.tag {
                    entry.other.push(v.tag);
                }
                if !v.other.is_empty() && entry.other != v.other {
                    entry.other.extend_from_slice(&v.other);
                }
            }
        }
        for alt in all.values_mut() {
            alt.other.sort_unstable();
            alt.other.dedup();
        }
        let i = self.opaque(Kind::Closure);
        if matches!(first, Port::Closure(_)) && !self.effects.returns.is_empty() {
            for p in values {
                if let Port::Closure(slot) = p {
                    let root = self.effects.origin(*slot);
                    self.effects.returns.join(root, i, site)?;
                }
            }
        }
        self.effects.closures.insert(i, all.into_values().collect());
        Ok(match first {
            Port::Variant(_) => Port::Variant(i),
            Port::Product(_) => Port::Product(i),
            Port::Choice(_) => Port::Choice(i),
            _ => Port::Closure(i),
        })
    }

    // Specialize every possible target for inference. A strict argument
    // can be shared. Computation arguments need their target's contract
    // before evaluation, so only the selected arm may force them.
    pub(in super::super) fn dispatch(
        &mut self,
        from: usize,
        site: &Node,
        mut apply: impl FnMut(&mut Self, Data) -> Check<Data>,
    ) -> Check<Data> {
        self.dispatch_tagged(from, site, |d, _, item| apply(d, item))
    }

    pub(super) fn dispatch_tagged(
        &mut self,
        from: usize,
        site: &Node,
        mut apply: impl FnMut(&mut Self, usize, Data) -> Check<Data>,
    ) -> Check<Data> {
        let root = self.effects.origin(from);
        // A recursive enum can refer to its own alternatives. A
        // repeated dispatch at the same syntax must use a real call.
        let entered =
            self.effects
                .returns
                .enter(root, site, self.effects.trees.contains_key(&root))?;
        let result = self.dispatch_cases(from, site, &mut apply);
        if entered {
            self.effects.returns.leave();
        }
        result
    }

    // TreeCallbacks.peel_iff, forwarded. A function transferred
    // between versions of a tree can be packed in another alternative
    // of its own table. Once all barriers are released this just
    // forwards a single immutable packet. Follow the actual tags on a
    // private cursor, leaving the source available to later calls.
    fn peel_forwards(
        &mut self,
        from: usize,
        variants: Rc<[Alternative]>,
        site: &Node,
    ) -> Check<(usize, Rc<[Alternative]>)> {
        let root = self.effects.origin(from);
        if !self.effects.returns.linked(root) {
            return Ok((from, variants));
        }
        let mut tags = Vec::new();
        for v in variants.iter() {
            if matches!(v.body, Data::Closure(0))
                && v.other.is_empty()
                && !self.effects.installations.contains_key(&v.tag)
                && let Some(Step::Handler(op)) = self.steps.get(v.tag)
                && let Control::Closing(Closing::Pack { layout, .. }) = op.as_ref()
                && let [Source::Cell(i)] = layout.as_slice()
                && self.effects.origin(*i) == root
            {
                tags.push(v.tag);
            }
        }
        if tags.is_empty() {
            return Ok((from, variants));
        }
        if tags.len() == variants.len() {
            return Err(unsupported(site));
        }
        tags.sort_unstable();
        let rest = variants
            .iter()
            .filter(|v| tags.binary_search(&v.tag).is_err())
            .cloned()
            .collect();
        let cursor = self.copy_closure(from, site)?;
        self.steps.push(Step::Set { to: cursor, from });
        let flag = self.transfer_cell(Expr::Literal(Value::Bit(false)));
        let start = self.steps.len();
        self.emit_control(Control::Closing(Closing::Open {
            from: cursor,
            tag: tags[0],
            other: tags[1..].to_vec(),
            first: cursor,
            hit: Some(flag),
        }));
        let miss = self.unless(Data::Scalar(Base::Bool, Expr::Read(flag + 1)), site)?;
        self.steps.push(Step::Jump(start));
        self.patch(miss);
        Ok((cursor, rest))
    }

    // Share the layout and control-flow emitter across call syntaxes.
    // The indirect call occurs once per alternative at compile time.
    fn dispatch_cases(
        &mut self,
        from: usize,
        site: &Node,
        apply: &mut dyn FnMut(&mut Self, usize, Data) -> Check<Data>,
    ) -> Check<Data> {
        let variants = self
            .effects
            .closures
            .get(&self.effects.origin(from))
            .ok_or_else(|| unsupported(site))?
            .clone();
        let (from, variants) = self.peel_forwards(from, variants, site)?;
        let mut arms = Vec::new();
        let mut packed = false;
        for (n, v) in variants.iter().enumerate() {
            let hit = (n + 1 < variants.len())
                .then(|| self.transfer_cell(Expr::Literal(Value::Bit(false))));
            let first = self.cells.len();
            let Some(Step::Handler(op)) = self.steps.get(v.tag) else {
                return Err(unsupported(site));
            };
            let Control::Closing(Closing::Pack { layout, .. } | Closing::Recipe { layout }) =
                op.as_ref()
            else {
                return Err(unsupported(site));
            };
            for s in layout.clone() {
                match s {
                    Source::Cell(i) if matches!(self.publish[i], Event::Pending(_)) => {
                        let to = self.pending_transfer(i, Expr::Read(i + 1));
                        self.list_links.push((i, to));
                        to
                    }
                    Source::Cell(i) => match Event::kind(&self.publish, i) {
                        Kind::Scalar => self.transfer_cell(Expr::Read(i + 1)),
                        Kind::List => {
                            let to = self.list_slot(Expr::Read(i + 1));
                            // An ordinary tag reopens the exact frozen
                            // payload inspected by choice_template. Only
                            // bare [] can acquire the other arm's layout.
                            // A recursive reply can still add other tags.
                            if self.known_empty(i)
                                && v.other.is_empty()
                                && !self.effects.recursive.values().flatten().any(|&slot| {
                                    self.effects.origin(slot) == self.effects.origin(from)
                                })
                            {
                                let empty = if self.general_empty(i) {
                                    lists::Writer::Empty
                                } else {
                                    lists::Writer::EmptyCapture(self.fixed_list(i))
                                };
                                if let Event::List { writer, .. } = &mut self.publish[to] {
                                    *writer = Some(empty);
                                }
                            }
                            self.list_links.push((i, to));
                            to
                        }
                        Kind::Closure => self.copy_closure(i, site)?,
                        kind => self.opaque(kind),
                    },
                    Source::Answer(id) => self.opaque(Kind::Answer(id)),
                };
            }
            let mut body = v.body.clone();
            relocate(&mut body, site, &mut |s| {
                let Source::Cell(i) = s else {
                    unreachable!("packed answers have a field")
                };
                first + i
            })?;
            self.emit_control(Control::Closing(Closing::Open {
                from,
                tag: v.tag,
                other: v.other.clone(),
                first,
                hit,
            }));
            let test = hit
                .map(|flag| self.unless(Data::Scalar(Base::Bool, Expr::Read(flag + 1)), site))
                .transpose()?;
            if let Some((owner, grant)) = self.effects.installations.get(&v.tag)
                && let Data::Callback(cb) = &mut body
            {
                Rc::make_mut(cb).installed_at(*owner, from, grant.clone());
            }
            let value = apply(self, v.tag, body)?;
            // SignedCallback.roundtrip. Packing a sole returned actual into
            // a join slot would hide its inverse crossings from transfer.
            if variants.len() == 1 && matches!(&value, Data::Callback(cb) if cb.has_credits()) {
                return Ok(value);
            }
            // Determine the result family after seeing every live arm.
            // A choice can absorb a plain value (e.g. the nil fallback
            // of an option with an opaque payload).
            if value.dispatchable()
                || matches!(
                    value,
                    Data::Symbol(..) | Data::Variant(..) | Data::Choice(_)
                )
            {
                packed = true;
            }
            if let Some(test) = test {
                let skip = self.steps.len();
                self.steps.push(Step::Jump(usize::MAX));
                self.patch(test);
                arms.push((test, skip, value));
            } else if !packed {
                let mut result = value;
                for (test, skip, value) in arms.into_iter().rev() {
                    self.patch(skip);
                    result = self.merge(test, value, result, site)?;
                }
                return Ok(result);
            } else {
                // Fall through from the last constructor. Jump from every
                // other one to its own packing code without examining any
                // unselected slot or evaluating the arm again.
                let mut producers = Vec::with_capacity(arms.len() + 1);
                if !matches!(value, Data::Never(_)) {
                    producers.push((None, value));
                }
                for (_, skip, v) in arms {
                    if matches!(v, Data::Never(_)) {
                        self.patch(skip);
                    } else {
                        producers.push((Some(skip), v));
                    }
                }
                return self.join_produced_closures(producers, site);
            }
        }
        Err(unsupported(site))
    }
}

// First rewrite absolute registers and live answers to field offsets.
// On entry these offsets are rebased to new registers. Literal values,
// lexical names, weak keys and the identities of references stay shared.
fn relocate(value: &mut Data, site: &Node, map: &mut impl FnMut(Source) -> usize) -> Check<()> {
    relocate_product(None, value, site, map)
}

// Only strict product fields have a live producer here. Opening a packet,
// building a layout recipe, or visiting a delayed environment must not
// emit evaluations. In particular a failed pattern writes no capture:
// freeze the guarded result, never both inputs to the branch.
fn relocate_product(
    mut pack: Option<&mut Driver<'_>>,
    value: &mut Data,
    site: &Node,
    map: &mut impl FnMut(Source) -> usize,
) -> Check<()> {
    match value {
        Data::Scalar(Base::Str, expr @ (Expr::Branch(..) | Expr::Binary(Op::Append, ..)))
            if let Some(d) = pack.as_deref_mut() =>
        {
            let i = d.slot(std::mem::replace(expr, Expr::Read(0)));
            *expr = Expr::Read(map(Source::Cell(i)) + 1);
        }
        Data::Scalar(_, expr) | Data::Inferred(expr, _) => relocate_expr(expr, site, map)?,
        Data::Dense(v) | Data::Numeric(dense::Function::Right(v) | dense::Function::QrRows(v)) => {
            v.data = map(Source::Cell(v.data));
            if let Some(i) = &mut v.rows {
                *i = map(Source::Cell(*i));
            }
        }
        Data::Numeric(_) => (),
        Data::Sequence(i)
        | Data::Pending(i)
        | Data::Closure(i)
        | Data::Variant(i, _)
        | Data::Choice(i) => *i = map(Source::Cell(*i)),
        Data::ReturnedArgs(from, inputs) => {
            *from = map(Source::Cell(*from));
            for arg in Rc::make_mut(inputs) {
                relocate(arg, site, map)?;
            }
        }
        Data::ListView(xs) => relocate(Rc::make_mut(xs), site, map)?,
        Data::Segments(xs) => {
            for part in Rc::make_mut(xs) {
                part.start = part.start.map(|i| map(Source::Cell(i)));
                part.end = map(Source::Cell(part.end));
                match &mut part.source {
                    lists::Run::List(source) => relocate(source, site, map)?,
                    lists::Run::Items(slot) => *slot = map(Source::Cell(*slot)),
                }
            }
        }
        Data::Packed(xs) => {
            let xs = Rc::make_mut(xs);
            xs.array = map(Source::Cell(xs.array));
            xs.lo = map(Source::Cell(xs.lo));
            xs.hi = map(Source::Cell(xs.hi));
        }
        Data::Columns(xs) => {
            for i in Rc::make_mut(&mut xs.slots) {
                *i = map(Source::Cell(*i));
            }
        }
        Data::Abstract(_) | Data::Queue(_) => return Err(mismatch(site)),
        Data::Resume(k) => {
            if matches!(k.reply, Ty::Local(_)) {
                return Err(mismatch(site));
            }
            let k = Rc::make_mut(k);
            k.source = Some(map(k.source.map_or(Source::Answer(k.owner), Source::Cell)));
        }
        Data::Fold(part) => {
            let part = Rc::make_mut(part);
            relocate(&mut part.source, site, map)?;
            if let Some(seed) = &mut part.seed {
                relocate(seed, site, map)?;
            }
        }
        Data::Lambda(local, ..) | Data::Thunk(local, ..) | Data::Continuation(local, _, _) => {
            relocate_env(Rc::make_mut(local), site, map)?
        }
        Data::Partial(p) => relocate_env(&mut Rc::make_mut(p).local, site, map)?,
        Data::Callback(cb) => relocate(&mut Rc::make_mut(cb).callee, site, map)?,
        Data::Computation(c) => relocate_env(&mut Rc::make_mut(c).env, site, map)?,
        Data::Keyed(body, _)
        | Data::Arithmetic(_, body, _)
        | Data::Restricted(_, body)
        | Data::Symbol(_, Some(body)) => relocate(Rc::make_mut(body), site, map)?,
        Data::Tuple(_) | Data::Constructor(..) => {
            for item in value.elements_mut() {
                relocate_product(pack.as_deref_mut(), item, site, map)?;
            }
        }
        Data::List(_) => {
            for item in value.elements_mut() {
                relocate(item, site, map)?;
            }
        }
        Data::Record(_, fields) => {
            *fields = records::rewrite(fields, |v| {
                relocate_product(pack.as_deref_mut(), v, site, map)
            })?;
        }
        Data::Optional(pair) => {
            let (present, value) = Rc::make_mut(pair);
            relocate(present, site, map)?;
            relocate(value, site, map)?;
        }
        Data::RuleAction(sequence) => {
            for parser in Rc::make_mut(sequence).parsers_mut() {
                relocate(parser, site, map)?;
            }
        }
        Data::Range(r) => relocate_range(Rc::make_mut(r), site, map)?,
        Data::Patch(patch) => {
            let references::Patch { path, change, .. } = Rc::make_mut(patch);
            for step in path {
                if let references::Access::Index(key) = step {
                    relocate_expr(key, site, map)?;
                }
            }
            match change {
                references::Change::Replace(value) => relocate(value, site, map)?,
                references::Change::Item(key, value) => {
                    relocate_expr(key, site, map)?;
                    relocate(value, site, map)?;
                }
                references::Change::Splice(range, insert) => {
                    relocate_range(range, site, map)?;
                    relocate_expr(insert, site, map)?;
                }
            }
        }
        Data::CheckedUpdate(_, value)
        | Data::CheckedRun(_, value)
        | Data::ReferenceGet(value)
        | Data::ReferenceRun(value) => relocate(Rc::make_mut(value), site, map)?,
        Data::SelectedRun(choice) => relocate(&mut Rc::make_mut(choice).callee, site, map)?,
        Data::ReadFirst(_) => (),
        Data::Cell(cell) => relocate_expr(&mut Rc::make_mut(cell).selected, site, map)?,
        Data::Handler(_, Some(bound)) => {
            let bound = Rc::make_mut(bound);
            relocate_env(&mut bound.local, site, map)?;
            if let Some((_, delayed)) = &mut bound.delayed {
                relocate_env(Rc::make_mut(delayed), site, map)?;
            }
        }
        Data::OpenMember(p) => {
            let p = Rc::make_mut(p);
            for value in &mut p.supplied {
                relocate(value, site, map)?;
            }
            relocate_env(&mut p.local, site, map)?;
        }
        Data::Function(_)
        | Data::Operation(..)
        | Data::Symbol(_, None)
        | Data::Parser(_)
        | Data::Handler(_, None)
        | Data::Never(_)
        | Data::Manuscript(_)
        | Data::Label(_) => (),
    }
    Ok(())
}

fn relocate_range(
    r: &mut flow::Range,
    site: &Node,
    map: &mut impl FnMut(Source) -> usize,
) -> Check<()> {
    relocate_expr(&mut r.start, site, map)?;
    if let Some(checked) = &mut r.checked_start {
        *checked = map(Source::Cell(*checked));
    }
    if let Some(flag) = &mut r.bounded {
        relocate_expr(flag, site, map)?;
    }
    if let Some(end) = &mut r.end {
        relocate_expr(end, site, map)?;
    }
    Ok(())
}

fn relocate_expr(expr: &mut Expr, site: &Node, map: &mut impl FnMut(Source) -> usize) -> Check<()> {
    // A repeated type parameter can leave a pure numeric conversion
    // around a captured register. Relocate the register, keep the cast.
    let mut expr = expr;
    while let Expr::Ascribe(_, inner) = expr {
        expr = inner;
    }
    match expr {
        Expr::Read(i) => *i = map(Source::Cell(*i - 1)) + 1,
        Expr::Literal(_) => (),
        Expr::Binary(Op::Add | Op::Sub, left, right) => {
            relocate_expr(left, site, map)?;
            relocate_expr(right, site, map)?;
        }
        _ => return Err(unsupported(site)),
    }
    Ok(())
}

fn relocate_env(env: &mut Env, site: &Node, map: &mut impl FnMut(Source) -> usize) -> Check<()> {
    if let Some((_, data)) = &mut env.marker {
        relocate(data, site, map)?;
    }
    if let Some(peers) = &mut env.peers {
        relocate_fields(
            Rc::make_mut(peers).iter_mut().map(|(k, v)| (k.as_str(), v)),
            site,
            map,
        )?;
    }
    relocate_fields(env.names.iter_mut(), site, map)
}

fn relocate_fields<'a>(
    fields: impl Iterator<Item = (&'a str, &'a mut Data)>,
    site: &Node,
    map: &mut impl FnMut(Source) -> usize,
) -> Check<()> {
    let mut ordered: Vec<_> = fields.collect();
    ordered.sort_unstable_by_key(|(name, _)| *name);
    for (_, value) in ordered {
        relocate(value, site, map)?;
    }
    Ok(())
}
