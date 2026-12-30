//! Reopen a recursive scheme at a concrete higher-order call. No
//! callback is invoked. An unknown layout stays on the ordinary path.
use super::*;
use crate::effect::nominal::syntax::script::lists::RowShape;

impl Driver<'_> {
    // [] has no physical row. A callback can still request fields,
    // positions or nested sequences. Only unpinned empty leaves can
    // acquire a layout here. Never execute the callback to sample it.
    pub(in super::super::super) fn empty_item_shape(
        &self,
        step: &Data,
        site: &Node,
    ) -> Option<RowShape> {
        let (g, item) = self.probe(&Env::default(), site, |s, _| {
            let mut budget = TREE_LIMIT;
            let callee = s.actual_shape(step, 2, &mut budget)?;
            let next = s.g.callable(callee).output;
            Some(s.g.callable(next).input)
        })?;
        g.empty_row(self, item, site)
    }

    pub(in super::super::super) fn recursive_columns(
        &self,
        f: &Definition,
        env: &Env,
        seed: Option<&str>,
    ) -> Option<RowShape> {
        let scheme = f.inferred.get()?;
        // A closed return layout needs no example from the caller.
        // Reopen a polymorphic item only for this instantiation.
        if seed.is_none() {
            let Ty::List(_, item, _, ListHead::Known(kind, _)) =
                scheme.after_inputs(f.params.len() + usize::from(f.receiver.is_some()))?
            else {
                return None;
            };
            // A union in a scheme can join the caller's element variable
            // with the constructor supplied by a recursive extension.
            // Reopen both at this call. The applied plan still requires
            // one layout for the complete join (§4.7b, RecursiveColumns).
            if kind.numeric() || matches!(&**item, Ty::Top) {
                return None;
            }
            if let Some(row) = item.closed_row(self) {
                return Some(row);
            }
        }
        self.recursive_plan(f, env, seed)?
            .captured_item(&|_| Some(RowShape::Leaf))
    }

    pub(in super::super::super) fn recursive_row(
        &self,
        f: &Definition,
        env: &Env,
    ) -> Option<RowShape> {
        let scheme = f.inferred.get()?;
        let arity = f.params.len() + usize::from(f.receiver.is_some());
        let result = scheme.after_inputs(arity)?;
        let candidate =
            |head: &Head| head.is_option(self) || matches!(head.owner, Nominal::Projected(_));
        match result {
            Ty::Output(_, b) if *b == Bound::UNIT => return Some(RowShape::Unit),
            Ty::Output(ids, b) if *b == Bound::NEVER && !ids.is_empty() => (),
            Ty::Product(..) => (),
            Ty::Enum(head, _) if candidate(head) => (),
            Ty::Packed(block) if candidate(block.head()) => (),
            _ => return None,
        }
        let row = result
            .closed_row(self)
            .or_else(|| self.recursive_plan(f, env, None)?.applied_row())?;
        matches!(
            row,
            RowShape::Tuple(_) | RowShape::Record(..) | RowShape::Opt(_)
        )
        .then_some(row)
    }

    fn recursive_plan(&self, f: &Definition, env: &Env, seed: Option<&str>) -> Option<ColumnPlan> {
        let (mut g, out, origins) = self.recursive_ports(f, env, seed)?;
        if seed.is_none() {
            return g.applied_plan(self, out, &f.body, origins);
        }
        g.resolve_column_plans(self);
        g.column_plans
            .into_iter()
            .find(|(n, _)| *n == f.body)
            .map(|(_, plan)| plan)
    }

    pub(in super::super::super) fn recursive_sum(
        &self,
        f: &Definition,
        env: &Env,
        owner: usize,
    ) -> Option<TreePort<'static>> {
        let (g, out, _) = self.recursive_ports(f, env, None)?;
        g.applied_tree(self, owner, out, &f.body, None)
    }

    fn recursive_ports(
        &self,
        f: &Definition,
        env: &Env,
        seed: Option<&str>,
    ) -> Option<(Graph, Id, HashMap<String, Id>)> {
        let scheme = f.inferred.get()?;
        let mut origins = HashMap::new();
        let mut budget = TREE_LIMIT;
        // The scheme and actual_shape supply the arguments. Avoid
        // instantiating unrelated definitions saved in the environment.
        let scope = Env::at(env.position);
        let (g, out) = self.probe(&scope, &f.body, |source, now| {
            let mut stage = scheme.instantiate(source.g);
            let mut ty = &scheme.ty;
            let mut state = None;
            if let Some(receiver) = &f.receiver {
                let Ty::Arrow(_, _, out) = ty else {
                    return None;
                };
                let value = env.get(&receiver.name)?;
                let actual = source.actual_shape(value, 2, &mut budget)?;
                stage = source.g.call(stage, actual, None, now);
                ty = out;
            }
            for param in &f.params {
                let Ty::Arrow(input, _, out) = ty else {
                    return None;
                };
                ty = out;
                let Param::Pattern {
                    node, effective, ..
                } = param
                else {
                    let unit = source.g.literal(Bound::UNIT);
                    stage = source.g.call(stage, unit, None, now);
                    continue;
                };
                let pattern = effective.open(node)?;
                if pattern.head.kind() == K::ParenthesizedPattern {
                    let actual =
                        source.reopen_pattern(&pattern.head, env, &mut origins, &mut budget)?;
                    stage = source.g.call(stage, actual, None, now);
                    continue;
                }
                let key = identifier(&pattern.head).ok()?;
                if key == "_" {
                    let ignored = source.g.port();
                    stage = source.g.call(stage, ignored, None, now);
                    continue;
                }
                let value = env.get(&key)?;
                let actual = if seed == Some(&key) {
                    let item = source.g.port();
                    let value = source.g.list(item, true);
                    state = Some(value);
                    value
                } else if let Data::Variant(slot, _) = value
                    && let Ty::Enum(head, _) = &**input
                    && let Some(args) = self.tree_parameters(*slot)
                {
                    let mut fields = Product::new();
                    for (index, arg) in args.iter().enumerate() {
                        let id = source
                            .g
                            .argument_shape(self, arg, &mut origins, &mut budget)?;
                        fields.insert(Field::Index(index), id);
                    }
                    let payload = match head.owner {
                        Nominal::MultiEnum(_) | Nominal::Struct { unary: false, .. } => {
                            let tuple = source.g.port();
                            source.g.product(tuple, fields, true);
                            tuple
                        }
                        Nominal::Enum(_) | Nominal::Struct { unary: true, .. } => {
                            *fields.get(&Field::Index(0))?
                        }
                        _ => return None,
                    };
                    source.g.variant(head.clone(), payload, true)
                } else if seed.is_none() {
                    source.reopen_value(value, &f.body, &mut origins, &mut budget)?
                } else {
                    source.actual_shape(value, 2, &mut budget)?
                };
                stage = source.g.call(stage, actual, None, now);
            }
            if let Some(state) = state {
                source.g.column_cell(&f.body, state, state, &origins);
            }
            Some(stage)
        })?;
        Some((g, out, origins))
    }
}

impl Source<'_, '_> {
    // An irrefutable tuple no longer has a binding of its own.
    // Give its leaves the same origins as separate arguments.
    fn reopen_pattern(
        &mut self,
        head: &Node,
        env: &Env,
        origins: &mut HashMap<String, Id>,
        budget: &mut usize,
    ) -> Option<Id> {
        *budget = budget.checked_sub(1)?;
        if head.kind() == K::IdentifierPattern {
            let key = identifier(head).ok()?;
            if key == "_" {
                return Some(self.g.port());
            }
            return self.reopen_value(env.get(&key)?, head, origins, budget);
        }
        if head.kind() != K::ParenthesizedPattern {
            return None;
        }
        let mut fields = Product::new();
        for (i, pattern) in head.children().enumerate() {
            let child = bindings::BindingShape::read_parameter(&pattern).ok()?;
            fields.insert(
                Field::Index(i),
                self.reopen_pattern(&child.head, env, origins, budget)?,
            );
        }
        if fields.is_empty() {
            return Some(self.g.literal(Bound::UNIT));
        }
        let id = self.g.port();
        self.g.product(id, fields, true);
        Some(id)
    }

    fn reopen_value(
        &mut self,
        value: &Data,
        site: &Node,
        origins: &mut HashMap<String, Id>,
        budget: &mut usize,
    ) -> Option<Id> {
        if !matches!(value, Data::Scalar(..) | Data::Never(_))
            && let Some(row) = lists::argument_shape(self.d, value, site)
        {
            return self.g.argument_shape(self.d, &row, origins, budget);
        }
        self.actual_shape(value, 2, budget)
    }

    // Reconstruct the closures in the same graph, so a captured
    // function's result depends on the argument it really receives.
    fn actual_shape(&mut self, value: &Data, depth: usize, budget: &mut usize) -> Option<Id> {
        *budget = budget.checked_sub(1)?;
        match value {
            Data::Callback(cb) => self.actual_shape(&cb.callee, depth, budget),
            Data::Closure(slot) if depth > 0 => {
                let mut bodies = self.d.effects.closure_bodies(*slot)?;
                let only = bodies.next()?;
                if bodies.next().is_some() {
                    return None;
                }
                self.actual_shape(only, depth - 1, budget)
            }
            Data::Restricted(_, v) => self.actual_shape(v, depth, budget),
            Data::Function(_) | Data::Partial(_) => {
                let (def, offset) = value.definition()?;
                let mut stage = def.inferred.get()?.instantiate(self.g);
                for _ in 0..offset + usize::from(def.receiver.is_some()) {
                    stage = self.g.callable(stage).output;
                }
                Some(stage)
            }
            Data::Lambda(env, node, supplied) if depth > 0 => {
                let mut params = HashMap::new();
                for name in node
                    .descendants()
                    .filter(|n| n.kind() == K::IdentifierExpression)
                {
                    let Ok(k) = identifier(&name) else { continue };
                    if let Some(x) = env.get(&k)
                        && !params.contains_key(&k)
                    {
                        let id = self
                            .actual_shape(x, depth - 1, budget)
                            .unwrap_or_else(|| self.g.port());
                        params.insert(k, id);
                    }
                }
                let mut scope = self.scoped(&params);
                scope.position = env.position;
                scope.lambda_from(node, *supplied, None)
            }
            _ => Some(self.g.constant(value).unwrap_or_else(|| self.g.port())),
        }
    }
}

impl Graph {
    // The family owns the argument order. A cell carries one value
    // register. Products retain their child identities separately.
    fn argument_shape(
        &mut self,
        d: &Driver<'_>,
        arg: &RowShape,
        origins: &mut HashMap<String, Id>,
        budget: &mut usize,
    ) -> Option<Id> {
        *budget = budget.checked_sub(1)?;
        let mut fields = Product::new();
        match arg {
            RowShape::Leaf => {
                let id = self.port();
                origins.insert(id.to_string(), id);
                return Some(id);
            }
            RowShape::Unit => {
                let id = self.port();
                self.supply(id, Bound::UNIT);
                return Some(id);
            }
            RowShape::Tuple(xs) => {
                for (i, v) in xs.iter().enumerate() {
                    fields.insert(Field::Index(i), self.argument_shape(d, v, origins, budget)?);
                }
            }
            RowShape::Record(name, xs) => {
                if let Some(name) = name {
                    let layout = d.attached.layouts.get(name.as_str())?;
                    if layout.arity == 0 {
                        return products::nominal(d, self, layout.id, true);
                    }
                }
                for (key, v) in xs.iter() {
                    fields.insert(
                        Field::Name(key.clone()),
                        self.argument_shape(d, v, origins, budget)?,
                    );
                }
            }
            RowShape::List(x) => {
                let child = self.argument_shape(d, x, origins, budget)?;
                return Some(self.list(child, true));
            }
            RowShape::Opt(x) => {
                let [just, _] = d.lib.option_tags()?;
                let child = self.argument_shape(d, x, origins, budget)?;
                return Some(self.enumeration(
                    just.owner,
                    d.types.enum_name(just.owner),
                    &[child],
                    true,
                ));
            }
            _ => return None,
        }
        let id = self.port();
        self.product(id, fields, true);
        if let RowShape::Record(Some(name), _) = arg {
            let layout = d.attached.layouts.get(name.as_str())?;
            return self.projected_receiver(name, layout, id);
        }
        Some(id)
    }
}

// An empty constructor has no stored example of its type arguments.
// Reopen the checked call if a different parameter or a fold item
// supplies a product. Only the result layout survives this query.
impl Driver<'_> {
    pub(in super::super::super) fn fold_tree(
        &self,
        owner: usize,
        step: &Data,
        source: &Data,
        site: &Node,
        path: Option<(&str, &[usize])>,
    ) -> Option<TreePort<'static>> {
        let shape = match source {
            Data::Columns(cols) => &cols.shape,
            Data::Sequence(_) | Data::Range(_) => &RowShape::Leaf,
            _ => return None,
        };
        if self.types.layout(owner).0 == 0 {
            return None;
        }
        let (g, out) = self.probe(&Env::default(), site, |s, _| {
            let mut budget = TREE_LIMIT;
            let fun = s.actual_shape(step, 2, &mut budget)?;
            let next = s.g.callable(fun).output;
            let arrow = s.g.callable(next);
            let input =
                s.g.argument_shape(self, shape, &mut HashMap::new(), &mut budget)?;
            s.g.flow(input, arrow.input);
            Some(arrow.output)
        })?;
        g.applied_tree(self, owner, out, site, path)
    }
}
