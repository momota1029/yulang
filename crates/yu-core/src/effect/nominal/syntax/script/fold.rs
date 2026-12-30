//! §3c.1. Keep partially applied folds as values. Only the last
//! application enters the traversal and exposes the callback's row.
use super::*;

#[derive(Clone)]
pub(super) struct Partial {
    pub source: Data,
    pub seed: Option<Data>,
}

fn gathered_position(top: &rows::AnyPosition, entry: Option<lists::Entry>) -> bool {
    match (top, entry) {
        (rows::AnyPosition::Alternatives(None), None) => true,
        (rows::AnyPosition::ProductFields { paths, .. }, Some(entry)) => {
            matches!(&**paths, [p] if matches!(p.position, rows::AnyPosition::Alternatives(None))
                && matches!(p.keys.as_slice(), [(rows::Field::Index(i),false)] if *i == 1-entry.scalar))
        }
        _ => false,
    }
}

fn domain(function: &Data) -> Option<(&Node, Option<&Env>)> {
    match function {
        Data::Lambda(env, n, index) if lambda::parameters(n).count() == index + 2 => {
            Some((n, Some(env)))
        }
        Data::Callback(c) => domain(&c.callee),
        Data::Restricted(_, f) => domain(f),
        _ => {
            let (f, index) = function.definition()?;
            let bindings::Param::Pattern { node, .. } = f.params.get(index)? else {
                return None;
            };
            let local = match function {
                Data::Partial(p) => Some(&p.local),
                _ => None,
            };
            Some((node, local))
        }
    }
}

fn item_columns(source: &Data) -> Option<&lists::RowShape> {
    match source {
        Data::Range(_) | Data::Sequence(_) => Some(&lists::RowShape::Leaf),
        Data::Columns(cols) => Some(&cols.shape),
        _ => None,
    }
}

impl Driver<'_> {
    fn captured_columns(
        &self,
        env: Option<&Env>,
        name: &str,
        site: &Node,
    ) -> Option<lists::RowShape> {
        let v = env?.get(name)?;
        if self.unpinned_seed(v) {
            return None;
        }
        lists::row_shape(self, v, site)
    }

    fn mapped_capture(
        &self,
        env: Option<&Env>,
        name: &str,
        site: &Node,
    ) -> Option<rows::ItemCenter<lists::RowShape>> {
        let v = env?.get(name)?;
        let mut budget = rows::TREE_LIMIT;
        self.mapped_value(v, site, &mut budget, 0, &mut false)
    }

    // A nonempty literal can supply the stored layout directly.
    // Keep paths to nested lists and sibling fields, even though an
    // applied structure itself needs a packet rather than columns.
    pub(super) fn stored_literal_position(
        &self,
        value: &Data,
        site: &Node,
    ) -> Option<rows::AnyPosition> {
        let Data::List(items) = value else {
            return None;
        };
        if items.is_empty() || items.owner().is_some() || items.top.is_some() {
            return None;
        }
        let mut stored = false;
        let rows::ItemCenter::List(_, item) =
            self.mapped_value(value, site, &mut { rows::TREE_LIMIT }, 0, &mut stored)?
        else {
            return None;
        };
        stored.then_some(())?;
        item.position()
    }

    fn mapped_value(
        &self,
        value: &Data,
        site: &Node,
        budget: &mut usize,
        depth: usize,
        stored: &mut bool,
    ) -> Option<rows::ItemCenter<lists::RowShape>> {
        use rows::{Field, ItemCenter as Slot};
        if depth > 128 || *budget == 0 || self.has_empty_column(value) {
            return None;
        }
        if let Some(top) = value.list_position() {
            return Some(Slot::List(arrays::Container::List, top.storage()?));
        }
        *budget -= 1;
        let mut read = |child: &Data| self.mapped_value(child, site, budget, depth + 1, stored);
        Some(match value {
            Data::Choice(_) => Slot::Any,
            Data::Record(Some(_), _) if self.applied_record_name(value).is_some() => {
                *stored = true;
                Slot::Any
            }
            Data::List(items) if items.owner().is_none() => {
                let (first, rest) = items.split_first()?;
                let mut row = read(first)?;
                for x in rest {
                    row.merge_rows(read(x)?);
                }
                Slot::List(arrays::Container::List, Rc::new(row))
            }
            Data::Tuple(xs) if !xs.is_empty() => Slot::Product(
                xs.iter()
                    .enumerate()
                    .map(|(i, child)| Some((Field::Index(i), read(child)?)))
                    .collect::<Option<_>>()?,
                Default::default(),
            ),
            Data::Record(None, fields) => {
                let mut optional = std::collections::BTreeSet::new();
                let parts = fields
                    .iter()
                    .map(|(name, child)| {
                        let key = Field::Name(name.clone());
                        let child = if let Data::Optional(pair) = child {
                            optional.insert(key.clone());
                            &pair.1
                        } else {
                            child
                        };
                        Some((key, read(child)?))
                    })
                    .collect::<Option<_>>()?;
                Slot::Product(parts, optional)
            }
            _ => Slot::Fixed(lists::row_shape(self, value, site)?),
        })
    }

    fn callback_position(
        &self,
        f: &Data,
        item: Option<&rows::AnyPosition>,
        shape: Option<&lists::RowShape>,
    ) -> Option<rows::AnyPosition> {
        match f {
            Data::Callback(c) if self.converted_output(c).is_none() => {
                self.callback_position(&c.callee, item, shape)
            }
            Data::Restricted(_, f) => self.callback_position(f, item, shape),
            Data::Lambda(env, n, 0) => {
                self.decisions
                    .column_plans
                    .get(n)?
                    .reply_position(item, shape, &|name| self.mapped_capture(Some(env), name, n))
            }
            _ => {
                let (def, start) = f.definition()?;
                if def.params.len() != start + 1 || def.receiver.is_some() {
                    return None;
                }
                let capture = |name: &str| {
                    let Data::Partial(p) = f else { return None };
                    self.mapped_capture(Some(&p.local), name, &def.body)
                };
                if let Some(bindings::Param::Pattern { node, .. }) = def.params.last()
                    && let Some(position) = self
                        .decisions
                        .column_plans
                        .get(node)
                        .and_then(|plan| plan.reply_position(item, shape, &capture))
                {
                    return Some(position);
                }
                def.inferred.get()?.callback_position(
                    &def.params,
                    &capture,
                    item,
                    shape,
                    self.attached.option_owner,
                )
            }
        }
    }

    fn fold_position(
        &self,
        source: &Data,
        seed: &Data,
        arg: &Data,
        site: &Node,
    ) -> Option<rows::AnyPosition> {
        if !seed.is_sequence() {
            return None;
        }
        if let Some(top) = seed.list_position() {
            return Some(top.clone());
        }
        // A run of finite alternatives also needs a tagged item when
        // the step carries that item into an open accumulator. Follow
        // only the item's path through the plan. A fixed reply still
        // uses its own columns.
        let packed = matches!(source, Data::Segments(_))
            && matches!(seed, Data::Sequence(i) if self.general_empty(*i));
        let item = source
            .list_position()
            .or(packed.then_some(&rows::AnyPosition::Item));
        let shape = item_columns(source);
        let mut open_run = packed;
        // A projected call site can know which columns need tags
        // before it knows the closure's other fields. A closed layout
        // is final. Specialize an open one at the actual callback.
        let mut open_position = None;
        for (key, closure) in std::iter::once((site, None)).chain(domain(arg)) {
            let Some(plan) = self.decisions.column_plans.get(key) else {
                continue;
            };
            if let Some(top) = plan.list_position(
                item,
                shape,
                &|name| self.mapped_capture(closure, name, key),
                |name| self.callback_position(closure?.get(name)?, item, shape),
            ) {
                // Recursive children already have a table, possibly with
                // a scalar key. Let gather_children retain it when the
                // plan asks for exactly that opaque position. An explicit
                // projection on the seed took priority above.
                if let Data::Packed(xs) = source
                    && matches!(seed, Data::Sequence(i) if self.general_empty(*i))
                    && gathered_position(&top, xs.entry)
                {
                    return None;
                }
                if top.closed() || closure.is_some() {
                    return Some(top);
                }
                open_position = Some(top);
                continue;
            }
            if open_run {
                let mut open = false;
                let shape = plan.resolve(
                    None,
                    &|name| lists::row_shape(self, closure?.get(name)?, key),
                    &|name| self.callback_row(closure?.get(name)?, site),
                    &mut open,
                );
                if !open && matches!(shape, lists::RowShape::List(_)) {
                    open_run = false;
                }
            }
        }
        open_position.or_else(|| open_run.then_some(rows::AnyPosition::Item))
    }

    fn callback_row(&self, f: &Data, site: &Node) -> Option<lists::RowShape> {
        match f {
            // A boundary can convert the result of the function inside.
            Data::Callback(c) if let Some(name) = self.converted_output(c) => {
                let mut budget = rows::TREE_LIMIT;
                match Base::from_name(&name) {
                    Some(_) => Some(lists::RowShape::Leaf),
                    None => self.record_columns(&name, site, &mut budget),
                }
            }
            Data::Callback(c) => self.callback_row(&c.callee, site),
            Data::Restricted(_, f) => self.callback_row(f, site),
            Data::Lambda(env, n, 0) => {
                let plan = self.decisions.column_plans.get(n)?;
                plan.callback_row(&|name| self.captured_columns(Some(env), name, n))
            }
            _ => {
                let (def, start) = f.definition()?;
                if def.params.len() != start + 1 || def.receiver.is_some() {
                    return None;
                }
                def.inferred.get()?.callback_row(self, def.params.len())
            }
        }
    }

    pub(super) fn fold_arg(
        &mut self,
        env: &Env,
        fold: Rc<Partial>,
        arg: Data,
        site: &Node,
    ) -> Check<Data> {
        let mut fold = Rc::unwrap_or_clone(fold);
        let Some(seed) = fold.seed.take() else {
            fold.seed = Some(arg);
            return Ok(Data::Fold(Rc::new(fold)));
        };
        if !arg.callable() {
            return Err(mismatch(site));
        }
        let mut source = self.list_input(fold.source);
        // A proven empty source leaves a polymorphic nullary seed
        // untouched. In particular no callback needs an invented item.
        if matches!(seed, Data::Symbol(_, None))
            && match &source {
                Data::Sequence(i) => self.known_empty(*i),
                Data::Columns(xs) => xs.iter().all(|&i| self.known_empty(i)),
                _ => false,
            }
        {
            return Ok(seed);
        }
        if matches!(
            seed,
            Data::Function(_)
                | Data::Lambda(..)
                | Data::Partial(_)
                | Data::Callback(_)
                | Data::Restricted(..)
                | Data::Closure(_)
        ) {
            return self.fold_function(source, seed, site, |d, state, item| {
                d.fold_step(env, &arg, state, item, site)
            });
        }
        if let Some(top) = self.fold_position(&source, &seed, &arg, site) {
            return self.fold_boxed_list(source, &seed, top, 0, site, |d, state, item| {
                d.fold_step(env, &arg, state, item, site)
            });
        }
        // A structural list already enumerates its actual items at
        // compile time. For an open empty accumulator keep
        // each value through this finite traversal, as for a literal.
        // A later item can differ in shape from the first.
        if let Data::List(xs) = &source
            && xs.top.is_none()
            && matches!(seed, Data::Sequence(i) if self.general_empty(i))
        {
            let mut state = Data::List(lists::Items::accumulator());
            self.traverse_from(source, site, 0, |d, item, _| {
                let next = d.fold_step(env, &arg, state.clone(), item, site)?;
                if !matches!(next, Data::Never(_)) {
                    state = next;
                }
                Ok(())
            })?;
            if let Data::List(rows) = &state
                && rows.owner().is_none()
                && rows.top.is_none()
            {
                state = self.literal_part(rows.to_vec(), site)?;
            }
            return Ok(state);
        }
        let mut joined = false;
        let mut center = None;
        for (node, _) in std::iter::once((site, None)).chain(domain(&arg)) {
            match self.decisions.column_plans.get(node) {
                Some(rows::ColumnPlan::Dynamic(top)) if center.is_none() => center = top.center(),
                Some(rows::ColumnPlan::JoinedInputs) => joined = true,
                _ => (),
            }
        }
        let (seed, start) = self.fold_initial(env, &mut source, &arg, seed, site, joined)?;
        // A named callback can hide the item layout until the
        // first real iteration. Keep the merged empty path and
        // resume after the consumed prefix (FoldChoice.fold_prefix).
        if matches!(seed, Data::Segments(_)) && center.is_none() {
            let top = seed
                .list_position()
                .cloned()
                .unwrap_or(rows::AnyPosition::Item);
            return self.fold_boxed_list(source, &seed, top, start, site, |d, state, item| {
                d.fold_step(env, &arg, state, item, site)
            });
        }
        let mut state = if let Some(center) = center {
            let slots = self.accumulator_slots(&center, site)?;
            self.write_joined(&slots, seed, site)?;
            slots
        } else {
            self.snapshot_accumulator(&seed, site)?
        };
        open_accumulator(&mut state);
        let start_pc = self.steps.len();
        self.traverse_from(source, site, start, |d, item, _| {
            let result = d.fold_step(env, &arg, state.clone(), item, site)?;
            if !matches!(result, Data::Never(_)) {
                // A callback may swap fields. Freeze the whole product
                // once before committing any of the new values.
                let result = match &result {
                    Data::Tuple(_) | Data::Record(..) => d.snapshot(&result, site)?,
                    _ => result,
                };
                d.write_joined(&state, result, site)?;
            }
            Ok(())
        })?;
        self.finish_column_fold(&state, start_pc);
        Ok(state)
    }

    // Arrange the accumulator before snapshotting. For a staged call the
    // domain can supply an entire tuple of layouts at the last argument.
    fn fold_initial(
        &mut self,
        env: &Env,
        source: &mut Data,
        arg: &Data,
        mut seed: Data,
        site: &Node,
        joined: bool,
    ) -> Check<(Data, usize)> {
        // A nullary seed has no payload to witness a callable slot.
        // Specialize with the first actual step of a nonempty literal.
        if matches!(&seed, Data::Symbol(Tag::Enum(_), None))
            && let Data::List(xs) = &*source
            && let Some(first) = xs.first()
            && first.callable_row()
        {
            seed = self.fold_step(env, arg, seed, first.clone(), site)?;
            self.tree_accumulator(&mut seed, arg, source, site)?;
            return Ok((seed, 1));
        }
        self.tree_accumulator(&mut seed, arg, source, site)?;
        if self.has_empty_column(source)
            && let Some(shape) = self.empty_item_shape(arg, site)
        {
            match source {
                Data::Sequence(_) => {
                    #[cfg(test)]
                    let start = self.steps.len();
                    let output = self.empty_columns(shape);
                    #[cfg(test)]
                    self.observe_empty_step(source, &output, start);
                    *source = output;
                }
                Data::Columns(cols) => {
                    // [[]] still makes one call. Keep all existing
                    // lengths and complete just the empty descendants.
                    let _ = cols.complete_for_reads(self, &shape);
                }
                _ => (),
            }
        }
        let mut missing = self.missing_choice_layouts(&seed);
        // FoldChoice.fold_prefix. For open joins the first real step
        // specializes the layout even when the seed alone was closed.
        if missing == 0 && !joined && !self.unpinned_seed(&seed) {
            return Ok((seed, 0));
        }
        for (key, closure) in std::iter::once((site, None)).chain(domain(arg)) {
            if let Some(plan) = self.decisions.column_plans.get(key) {
                let item = item_columns(source);
                let mut open = false;
                let shape = plan.resolve(
                    item,
                    &|name| lists::row_shape(self, closure?.get(name)?, key),
                    &|name| self.callback_row(closure?.get(name)?, site),
                    &mut open,
                );
                self.plan_seed(&mut seed, &shape);
                if !open && missing == 0 && !joined {
                    return Ok((seed, 0));
                }
            }
        }
        // Specialize real steps only. Each extra prefix step requires
        // strictly fewer unknown constructor layouts. This also covers
        // an empty list filled only after a sibling changes from nil to
        // just. Never execute a probe callback on the empty path.
        let mut start = 0;
        while let Some((branch, item)) = self.fold_head(source, start, site)? {
            let next = self.fold_step(env, arg, seed.clone(), item, site)?;
            seed = if let Some(branch) = branch {
                self.patch(branch);
                self.merge(branch, next, seed, site)?
            } else {
                next
            };
            start += 1;
            if missing == 0 {
                break;
            }
            let now = self.missing_choice_layouts(&seed);
            if now >= missing || (now == 0 && !self.unpinned_seed(&seed)) {
                break;
            }
            missing = now;
        }
        Ok((seed, start))
    }

    // Finish emitting indexing temporaries before entering the callback.
    // The loop and the prefix use offsets on exactly the same source.
    fn fold_head(
        &mut self,
        source: &mut Data,
        offset: usize,
        site: &Node,
    ) -> Check<Option<(Option<usize>, Data)>> {
        let first = match source {
            Data::Range(range) => {
                // Save both bounds before entering the first callback.
                if offset == 0 {
                    let range = Rc::make_mut(range);
                    range.start = self.push(range.start.clone(), Event::Private);
                    range.end = range.end.take().map(|v| self.push(v, Event::Private));
                }
                let index = range.at_offset(offset);
                let branch = if let Some(past) = range.past(index.clone()) {
                    let take = Expr::Branch(
                        Box::new(past),
                        Box::new(Expr::Literal(Value::Bit(false))),
                        Box::new(Expr::Literal(Value::Bit(true))),
                    );
                    Some(self.unless(Data::Scalar(Base::Bool, take), site)?)
                } else {
                    None
                };
                (branch, Data::Scalar(Base::Int, index))
            }
            Data::List(xs) => return Ok(xs.get(offset).cloned().map(|item| (None, item))),
            Data::Segments(xs) => {
                let index = Expr::Literal(Value::Num(offset.into()));
                let test = Expr::Binary(
                    Op::Greater,
                    Box::new(lists::segments_length(xs)),
                    Box::new(index.clone()),
                );
                let branch = self.unless(Data::Scalar(Base::Bool, test), site)?;
                (Some(branch), self.segment_item(xs, index, true, site)?)
            }
            Data::Packed(xs) => {
                let index = xs.front(offset);
                let within =
                    Expr::Binary(Op::Greater, Box::new(xs.back(0)), Box::new(index.clone()));
                let branch = self.unless(Data::Scalar(Base::Bool, within), site)?;
                (Some(branch), self.packed_item(xs, index, site)?)
            }
            Data::Record(Some(name), fields) => {
                let order = self.attached.projections(name, site)?;
                let Some(first) = order.get(offset) else {
                    return Ok(None);
                };
                let item = fields.get(first).ok_or_else(|| mismatch(site))?;
                (None, item.clone())
            }
            _ => {
                let xs = match &*source {
                    Data::Sequence(i) => *i,
                    Data::Columns(cols) => cols[0],
                    _ => return Err(unsupported(site)),
                };
                let index = Expr::Literal(Value::Num(offset.into()));
                let test = Expr::Binary(
                    Op::Greater,
                    Box::new(self.list_length(xs)),
                    Box::new(index.clone()),
                );
                let branch = self.unless(Data::Scalar(Base::Bool, test), site)?;
                let item = if let Data::Columns(cols) = source {
                    let head = self.slot(index);
                    cols.read(self, head, true, site)?
                } else {
                    self.list_step(xs, index)
                };
                (Some(branch), item)
            }
        };
        Ok(Some(first))
    }

    fn unpinned_seed(&self, value: &Data) -> bool {
        match value {
            Data::Tuple(items) => items.iter().any(|v| self.unpinned_seed(v)),
            Data::Record(_, fields) => fields.values().any(|v| self.unpinned_seed(v)),
            _ => self.has_empty_column(value),
        }
    }

    fn plan_seed(&mut self, seed: &mut Data, shape: &lists::RowShape) {
        use lists::RowShape;
        match (seed, shape) {
            (v @ Data::Sequence(_), RowShape::List(row))
                if **row != RowShape::Leaf && self.unpinned_seed(v) =>
            {
                *v = self.empty_columns((**row).clone());
            }
            (Data::Columns(cols), RowShape::List(row)) => {
                let _ = cols.complete(self, row);
            }
            (Data::Tuple(values), RowShape::Tuple(fields)) if values.len() == fields.len() => {
                for (item, field) in Rc::make_mut(values).iter_mut().zip(fields.iter()) {
                    self.plan_seed(item, field);
                }
            }
            (Data::Record(name, values), RowShape::Record(owner, fields))
                if name == owner && values.len() == fields.len() =>
            {
                let values = Rc::make_mut(values);
                for (key, field) in fields.iter() {
                    if let Some(value) = values.get_mut(key) {
                        self.plan_seed(value, field);
                    }
                }
            }
            _ => (),
        }
    }

    fn fold_step(
        &mut self,
        env: &Env,
        arg: &Data,
        state: Data,
        item: Data,
        site: &Node,
    ) -> Check<Data> {
        let next = self.supply(env, arg.clone(), state, site)?;
        if matches!(next, Data::Never(_)) {
            return Ok(next);
        }
        self.supply(env, next, item, site)
    }
}

fn open_accumulator(v: &mut Data) {
    match v {
        Data::Scalar(_, e) => *v = Data::Inferred(e.clone(), None),
        Data::Tuple(items) => {
            for item in Rc::make_mut(items) {
                open_accumulator(item);
            }
        }
        Data::Record(None, fields) => {
            for item in Rc::make_mut(fields).values_mut() {
                open_accumulator(item);
            }
        }
        _ => (),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Count copies of the effect in the program as well as observing
    // its dynamic trace. Two copies could still print the right output.
    fn writes(script: &Script) -> usize {
        script
            .publish
            .iter()
            .filter(|e| matches!(e, Event::Write))
            .count()
    }

    #[test]
    fn closed_callback_results_need_only_one_loop_body() {
        let lib = Prelude::load_standard().unwrap();
        for collect in [
            r"xs.fold []: \out x -> out+[f x]",
            "xs.map f",
            "std::data::list::map xs f",
        ] {
            let src = format!(
                r#"my collect (xs:list int) f = {collect}
my visit xs = collect xs: \i ->
    say i
    (true,[i,2])
visit []
visit [1,2,1]"#
            );
            let code = lib.compile_script(src.clone().into()).unwrap();
            let mut out = Vec::new();
            let result = code.run(&mut out, 128).unwrap();
            assert_eq!(out, b"1\n2\n1\n");
            assert_eq!(
                result,
                ["[]", "[(true, [1, 2]), (true, [2, 2]), (true, [1, 2])]"]
            );
            assert_eq!(writes(&code), 2, "{src}");
        }
    }

    #[test]
    fn a_closed_anonymous_row_plans_one_body_for_empty_and_nonempty_inputs() {
        let src = r#"my visit (xs:list int) =
    xs.map: \i ->
        say i
        {v:[i],ok:true}
visit []
visit [3,4]"#;
        let code = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .unwrap();
        let mut out = Vec::new();
        let result = code.run(&mut out, 128).unwrap();
        assert_eq!(out, b"3\n4\n");
        assert_eq!(result, ["[]", "[{ok: true, v: [3]}, {ok: true, v: [4]}]"]);
        assert_eq!(writes(&code), 2);
    }

    #[test]
    fn optional_rows_use_the_solved_payload_without_duplicating_the_mapper() {
        let src = r#"my visit (xs:list int) =
    xs.map: \i ->
        say i
        if i == 0: nil else: just [i,1]
visit []
visit [0,2,3]"#;
        let code = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .unwrap();
        let mut out = Vec::new();
        let result = code.run(&mut out, 128).unwrap();
        assert_eq!(out, b"0\n2\n3\n");
        assert_eq!(
            result,
            ["[]", "[opt::nil, opt::just [2, 1], opt::just [3, 1]]"]
        );
        assert_eq!(writes(&code), 2);
    }

    #[test]
    fn a_reused_literal_prefix_rebinds_each_result_to_its_new_lambda() {
        let code = Prelude::standard()
            .unwrap()
            .compile_script(
                r#"my collect f _ =
    my ys = [1,2].fold []: \out x ->
        say x
        out+[f x]
    ys[1]
my a = collect (\_ -> 11)
my b = collect (\_ -> 22)
a()
b()"#
                    .into(),
            )
            .unwrap();
        let mut out = Vec::new();
        assert_eq!(code.constant_hits, 1);
        assert_eq!(code.run(&mut out, 64).unwrap(), ["11", "22"]);
        assert_eq!(out, b"1\n2\n1\n2\n");
        assert_eq!(writes(&code), 2);
    }

    #[test]
    fn supplied_functions_use_their_own_results_after_partial_application() {
        let src = r#"my collect xs f = xs.fold []: \out x -> out+[f x]
my tag (i:int) =
    say i
    false
my pair (k:int) (i:int) =
    say i
    (true,[k,i])
my xs = [1,3]
collect xs tag
collect xs (pair 5)"#;
        let program = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .unwrap();
        let mut out = Vec::new();
        assert_eq!(
            program.run(&mut out, 64).unwrap(),
            ["[false, false]", "[(true, [5, 1]), (true, [5, 3])]"]
        );
        assert_eq!(out, b"1\n3\n1\n3\n");
        assert_eq!(writes(&program), 2);
    }

    #[test]
    fn nesting_maps_does_not_duplicate_the_innermost_effect() {
        let src = r#"[1,2].map: \a ->
    [1,2].map: \b ->
        [1,2].map: \c ->
            say 1
            42"#;
        let lib = Prelude::load_standard().unwrap();
        for _ in 0..2 {
            let script = lib.compile_script(src.into()).unwrap();
            let mut out = Vec::new();
            assert_eq!(
                script.run(&mut out, 64).unwrap(),
                ["[[[42, 42], [42, 42]], [[42, 42], [42, 42]]]"]
            );
            assert_eq!(out, b"1\n".repeat(8));
            assert_eq!(writes(&script), 1);
        }
    }
}
