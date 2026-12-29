//! Reopen a recursive scheme at a concrete higher-order call. No
//! callback is invoked. An unknown layout stays on the ordinary path.
use super::*;
use crate::effect::nominal::syntax::script::lists::RowShape;

impl Driver<'_> {
    // [] has no physical row. The step can still demand a tuple via
    // projections or a pattern. Only an unpinned empty may acquire a
    // layout this way. Emit the same checked body on ordinary inputs.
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
        let width = if let Some(args) = g.products.get(&item) {
            if !product::tuple(args) {
                return None;
            }
            args.len()
        } else {
            let index = g
                .positions
                .iter()
                .filter(|p| p.input == item)
                .map(|p| p.index)
                .max()?;
            index.checked_add(1)?.max(2)
        };
        (2..=TREE_LIMIT)
            .contains(&width)
            .then(|| RowShape::Tuple(vec![RowShape::Leaf; width].into()))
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
                scheme.after_inputs(f.params.len())?
            else {
                return None;
            };
            if kind.numeric() || matches!(&**item, Ty::Top | Ty::Union(_)) {
                return None;
            }
            if let Some(row) = item.closed_row(self) {
                return Some(row);
            }
        }
        let mut origins = HashMap::new();
        let mut budget = TREE_LIMIT;
        // The scheme and actual_shape supply the arguments. Avoid
        // instantiating unrelated definitions saved in the environment.
        let scope = Env::at(env.position);
        let (mut g, out) = self.probe(&scope, &f.body, |source, now| {
            let mut stage = scheme.instantiate(source.g);
            let mut ty = &scheme.ty;
            let mut state = None;
            for param in &f.params {
                let Param::Pattern {
                    node, effective, ..
                } = param
                else {
                    return None;
                };
                let key = identifier(&effective.open(node)?.head).ok()?;
                let value = env.get(&key)?;
                let Ty::Arrow(input, _, out) = ty else {
                    return None;
                };
                ty = out;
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
                } else if seed.is_none()
                    && let Some(row) = lists::row_shape(self, value, &f.body)
                    && !matches!(row, RowShape::Leaf | RowShape::Unit)
                {
                    source
                        .g
                        .argument_shape(self, &row, &mut origins, &mut budget)?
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
        if seed.is_none() {
            return g.applied_columns(self, out, &f.body, origins);
        }
        g.resolve_column_plans(self);
        g.column_plans
            .iter()
            .find(|(n, _)| *n == f.body)?
            .1
            .captured_item(&|_| Some(RowShape::Leaf))
    }
}

impl Source<'_, '_> {
    // Reconstruct the closures in the same graph, so a captured
    // function's result depends on the argument it really receives.
    fn actual_shape(&mut self, value: &Data, depth: usize, budget: &mut usize) -> Option<Id> {
        *budget = budget.checked_sub(1)?;
        match value {
            Data::Callback(cb) => self.actual_shape(&cb.callee, depth, budget),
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
            RowShape::Record(None, xs) => {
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
