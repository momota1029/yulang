//! The two spellings of §6.2 differ only in the implicit receiver
//! and the names of its parameters. Both install the same dictionary.
use super::*;

fn column(ty: ResultType, variables: &HashMap<String, usize>, head: &Node) -> Check<Column> {
    match ty {
        ResultType::Atom(b) => Ok(Column::Fixed(b)),
        ResultType::Param(name) => variables
            .get(&name)
            .copied()
            .map(Column::Parameter)
            .ok_or_else(|| error(head, Cause::Unknown(name))),
    }
}

impl Catalog {
    // §6.3. An associated result can mention a nominal type that
    // implements no role. Its parameters must still be comparable.
    pub(in super::super) fn register_shape(&mut self, owner: &str, fields: &Shape) {
        let id = self.layouts.len();
        let columns: Option<Vec<_>> = fields
            .ordered
            .iter()
            .map(|(name, _)| {
                let ty = result_type(&self.aliases, &fields.types[name]).ok()?;
                Some((
                    name.clone(),
                    column(ty, &fields.vars, &fields.types[name]).ok()?,
                ))
            })
            .collect();
        let mut parameters = vec![Vec::new(); fields.vars.len()];
        if let Some(cols) = &columns {
            for (name, col) in cols {
                if let Column::Parameter(i) = col {
                    parameters[*i].push(name.clone());
                }
            }
            self.projected_fields
                .extend(fields.ordered.iter().map(|(name, _)| name.clone()));
        }
        self.layouts.insert(
            owner.to_owned(),
            Arc::new(Layout {
                id,
                arity: fields.vars.len(),
                fields: columns,
                repeated: parameters.iter().any(|p| p.len() > 1),
                parameters,
                entries: HashMap::new(),
            }),
        );
    }

    // Standalone impl heads may rename the enclosing type parameters.
    // Map the fresh variables by position, never by spelling.
    pub(in super::super) fn implement(
        &mut self,
        shapes: &HashMap<String, Rc<Shape>>,
        node: &Node,
        effects: &effects::Catalog,
    ) -> Check<()> {
        let (head, clauses, block) = conditions::parts(node)?;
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
            if !clauses.is_empty() {
                return Err(unsupported(node));
            }
            return self.attach_fold(&owner, fields, &block, &vars);
        }
        let [_, key] = children(&head, [K::TypeApplyArgument, K::TypeApplyArgument])?;
        self.install(
            &owner,
            fields,
            &vars,
            (&head, &block, clauses),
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
        let (head, clauses, block) = conditions::parts(node)?;
        let name = identifier(&head)?;
        if self.fold && name == "Fold" && !self.roles.contains_key(&name) {
            if !clauses.is_empty() || head.first_child().is_some() {
                return Err(unsupported(&head));
            }
            return self.attach_fold(owner, fields, &block, &fields.vars);
        }
        self.install(
            owner,
            fields,
            &fields.vars,
            (&head, &block, clauses),
            effects,
            roles::inputs(&head)?,
        )
    }

    fn install(
        &mut self,
        owner: &str,
        fields: &Shape,
        vars: &HashMap<String, usize>,
        (head, block, mut clauses): (&Node, &Node, Vec<Node>),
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
        let mut statements = acts::statements(block).peekable();
        while let Some(c) = statements.next_if(|s| s.kind() == K::WhereClause) {
            clauses.push(c);
        }
        let conditions = conditions::Conditions::read(self, effects, vars, clauses.into_iter())?;
        let needs: Arc<[Need]> = conditions.needs.into();
        let role = self
            .roles
            .get(&name)
            .ok_or_else(|| error(head, Cause::Unknown(name)))?;
        let key = primitive(&self.aliases, &input)?;
        let (mut outputs, members) = roles::declarations(statements)?;
        let rows = role
            .signature
            .bind_rows(effects, head, &mut outputs, &conditions.rows)?;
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
        let output = match &out {
            ResultType::Param(name) if conditions.values.contains_key(name) => {
                let j = conditions.values[name];
                match needs[j].expected {
                    Some(b) => Output::Direct(Column::Fixed(b)),
                    None => Output::Child(j),
                }
            }
            _ => Output::Direct(column(out, vars, head)?),
        };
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
                let from = column(result_type(&self.aliases, ty)?, &fields.vars, head)?;
                if Output::Direct(from) == output {
                    direct = Some(Method::Field(name));
                } else if !matches!((from,output), (Column::Fixed(a),Output::Direct(Column::Fixed(b))) if a.below(b))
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
                    needs: needs.clone(),
                    projected: declared
                        .slots
                        .iter()
                        .filter_map(|&i| match &rows[i] {
                            Row::Child(j, k) => Some((*j, *k)),
                            _ => None,
                        })
                        .collect(),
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
        let layout = self
            .layouts
            .get_mut(owner)
            .ok_or_else(|| error(head, Cause::Unknown(owner.to_owned())))?;
        Arc::make_mut(layout)
            .entries
            .entry((role.signature.id, key))
            .and_modify(|slot| *slot = None)
            .or_insert(Some(Dictionary {
                output,
                bodies,
                needs,
                rows: rows.into(),
            }));
        Ok(())
    }
}
