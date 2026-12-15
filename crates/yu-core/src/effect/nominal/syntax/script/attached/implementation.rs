//! The two spellings of §6.2 differ only in the implicit receiver
//! and the names of its parameters. Both install the same dictionary.
use super::*;

impl Driver<'_> {
    pub(in super::super) fn call_dictionary(
        &mut self,
        env: &Env,
        value: Data,
        method: &str,
        key: Data,
        site: &Node,
        call_end: &Node,
    ) -> Check<Data> {
        let Data::Record(Some(owner), fields) = &value else {
            return Err(mismatch(site));
        };
        // Both operands are already values, including when the body
        // ignores one of them or uses the key more than once.
        let id = match self.attached.select(owner, method, &key, site)? {
            Method::Field(field) => return Ok(fields[field].clone()),
            Method::Computed(id) => *id,
        };
        let body = self.attached.bodies[id].clone();
        let calls = self.check_method_body(&body)?;
        let mut local = Env::default();
        local.inherit(env);
        local.insert(body.receiver.clone(), value);
        if body.argument != "_" {
            local.insert(body.argument.clone(), key);
        }
        let first = self.effects.pending();
        let result = match calls {
            Calls::Leaf => self.call_body(&mut local, &body.expr)?,
            // Selection errors point at the method. Only the final
            // argument establishes whether the application is in tail position.
            Calls::MayReenter => self.dictionary_body(&body, &mut local, call_end)?,
        };
        self.effects.locate_sends(first, &body.expr, site);
        let Column::Fixed(target) = body.output else {
            return Ok(result);
        };
        let result = self.scalar_input(result, site);
        if matches!(result, Data::Never(_)) || matches!(result,Data::Scalar(from,_) if from==target)
        {
            return Ok(result);
        }
        let expr = match result {
            Data::Scalar(from, expr) if from.below(target) => {
                Expr::Ascribe(Union::atom(target), Box::new(expr))
            }
            other => other.require(target, site)?,
        };
        Ok(self.store(target, expr))
    }
}

impl Catalog {
    // Standalone impl heads may rename the enclosing type parameters.
    // Map the fresh variables by position, never by spelling.
    pub(in super::super) fn implement(
        &mut self,
        shapes: &HashMap<String, Rc<Shape>>,
        node: &Node,
        effects: &effects::Catalog,
    ) -> Check<()> {
        let [head, block] = children(node, [K::TypeExpression, K::IndentedStatementBlock])
            .or_else(|_| children(node, [K::TypeExpression, K::BracedStatementBlockExpression]))?;
        let mut args = head.children();
        let receiver = args
            .next()
            .filter(|a| a.kind() == K::TypeApplyArgument)
            .ok_or_else(|| unsupported(&head))?;
        let mut ty = one(&receiver, K::TypeExpression)?;
        if let Ok(group) = one(&ty, K::ParenthesizedTypeGroup) {
            ty = one(&group, K::TypeExpression)?;
        }
        let owner = identifier(&ty)?;
        let fields = shapes
            .get(&owner)
            .ok_or_else(|| error(&ty, Cause::Unknown(owner.clone())))?;
        let mut vars = HashMap::new();
        for arg in ty.children() {
            if arg.kind() != K::TypeApplyArgument {
                return Err(unsupported(&arg));
            }
            let name = parameter(&arg)?;
            if vars.insert(name, vars.len()).is_some() {
                return Err(unsupported(&arg));
            }
        }
        if vars.len() != fields.vars.len() {
            return Err(error(&ty, Cause::Arity));
        }
        let name = identifier(&head)?;
        if self.fold && name == "Fold" && !self.roles.contains_key(&name) && args.next().is_none() {
            return self.attach_fold(&owner, fields, &block, &vars);
        }
        let [_, key] = children(&head, [K::TypeApplyArgument, K::TypeApplyArgument])?;
        self.install(
            &owner,
            fields,
            &vars,
            (&head, &block),
            effects,
            (one(&key, K::TypeExpression)?, None),
        )
    }

    pub(in super::super) fn attach(
        &mut self,
        owner: &str,
        fields: &Shape,
        node: &Node,
        effects: &effects::Catalog,
    ) -> Check<()> {
        let [head, block] = children(node, [K::TypeExpression, K::IndentedStatementBlock])
            .or_else(|_| children(node, [K::TypeExpression, K::BracedStatementBlockExpression]))?;
        let name = identifier(&head)?;
        if self.fold && name == "Fold" && !self.roles.contains_key(&name) {
            if head.first_child().is_some() {
                return Err(unsupported(&head));
            }
            return self.attach_fold(owner, fields, &block, &fields.vars);
        }
        self.install(
            owner,
            fields,
            &fields.vars,
            (&head, &block),
            effects,
            roles::inputs(&head)?,
        )
    }

    fn install(
        &mut self,
        owner: &str,
        fields: &Shape,
        vars: &HashMap<String, usize>,
        (head, block): (&Node, &Node),
        effects: &effects::Catalog,
        (input, named): (Node, Option<Node>),
    ) -> Check<()> {
        let name = identifier(head)?;
        // Use the standard Index signature checked in build/index.rs
        // unless a declaration in this module already owns the name.
        if self.index && name == "Index" && !self.roles.contains_key(&name) {
            self.roles.insert(
                name.clone(),
                Role {
                    methods: HashMap::from([("index".into(), Contract::default())]),
                    signature: Arc::new(Signature {
                        id: INDEX,
                        name: name.clone(),
                        output: "value".into(),
                        rows: Vec::new(),
                    }),
                    default: None,
                },
            );
        }
        let role = self
            .roles
            .get_mut(&name)
            .ok_or_else(|| error(head, Cause::Unknown(name)))?;
        let key = primitive(&self.aliases, &input)?;
        let (mut outputs, members) = roles::declarations(acts::statements(block))?;
        let rows = role.signature.bind_rows(effects, head, &mut outputs)?;
        if let Some(extra) = outputs
            .iter()
            .find(|t| identifier(t).is_ok_and(|name| name != role.signature.output))
        {
            return Err(error(extra, Cause::Unknown(identifier(extra)?)));
        }
        let decl = outputs.pop();
        if named.is_some() && decl.is_some() {
            return Err(error(head, Cause::Duplicate(role.signature.output.clone())));
        }
        let out = if let Some(ty) = named.or(decl) {
            let label = identifier(&ty)?;
            if label != role.signature.output {
                return Err(error(&ty, Cause::Unknown(label)));
            }
            result_type(&self.aliases, &one(&ty, K::TypeExpression)?)?
        } else {
            ResultType::Atom(
                role.default
                    .ok_or_else(|| error(head, Cause::Unknown(role.signature.output.clone())))?,
            )
        };
        let column = |ty, variables: &HashMap<String, usize>| -> Check<Column> {
            match ty {
                ResultType::Atom(b) => Ok(Column::Fixed(b)),
                ResultType::Param(name) => variables
                    .get(&name)
                    .copied()
                    .map(Column::Parameter)
                    .ok_or_else(|| error(head, Cause::Unknown(name))),
            }
        };
        let output = column(out, vars)?;
        let mut bodies = HashMap::new();
        for (pat, rhs) in members {
            let [this, method, arg] = children(
                &pat,
                [
                    K::IdentifierPattern,
                    K::PatternFieldTail,
                    K::PatternMlApplicationTail,
                ],
            )?;
            let receiver = identifier(&this)?;
            let arg = one(&one(&arg, K::Pattern)?, K::IdentifierPattern)?;
            let argument = identifier(&arg)?;
            if argument == receiver || receiver == "_" {
                return Err(unsupported(&pat));
            }
            let label = identifier(&method)?;
            let Some(declared) = role.methods.get(&label) else {
                return Err(error(&method, Cause::Unknown(label)));
            };
            let body = rhs.ok_or_else(|| unsupported(&pat))?;
            let projection = children(&body, [K::IdentifierExpression, K::FieldTail])
                .ok()
                .filter(|[base, _]| identifier(base).is_ok_and(|n| n == receiver));
            let mut direct = None;
            if let Some([_, field]) = projection {
                let name = identifier(&field)?;
                let ty = fields
                    .types
                    .get(&name)
                    .ok_or_else(|| error(&field, Cause::Unknown(name.clone())))?;
                let from = column(result_type(&self.aliases, ty)?, &fields.vars)?;
                if from == output {
                    direct = Some(Method::Field(name));
                } else if !matches!((from,output), (Column::Fixed(a),Column::Fixed(b)) if a.below(b))
                {
                    return Err(mismatch(&field));
                }
            }
            let plan = direct.unwrap_or_else(|| {
                let id = self.bodies.len();
                self.bodies.push(Rc::new(Body {
                    owner: owner.into(),
                    receiver,
                    argument,
                    key,
                    output,
                    declared: declared.bound(&rows),
                    expr: body,
                    checked: Default::default(),
                }));
                Method::Computed(id)
            });
            if bodies.insert(label.clone(), plan).is_some() {
                return Err(error(&method, Cause::Duplicate(label)));
            }
        }
        if bodies.len() != role.methods.len() {
            return Err(error(head, Cause::InvalidConstruction));
        }
        let id = self.layouts.len();
        let layout = self.layouts.entry(owner.to_owned()).or_insert_with(|| {
            self.projected_fields
                .extend(fields.ordered.iter().map(|(name, _)| name.clone()));
            Arc::new(Layout {
                id,
                arity: fields.vars.len(),
                fields: fields
                    .ordered
                    .iter()
                    .map(|(name, _)| {
                        let ty = result_type(&self.aliases, &fields.types[name]).ok()?;
                        Some((name.clone(), column(ty, &fields.vars).ok()?))
                    })
                    .collect(),
                entries: HashMap::new(),
            })
        });
        Arc::make_mut(layout)
            .entries
            .entry((role.signature.id, key))
            .and_modify(|slot| *slot = None)
            .or_insert(Some(Dictionary {
                output,
                bodies,
                rows,
            }));
        Ok(())
    }
}
