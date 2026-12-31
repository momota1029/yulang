//! The two spellings of §6.2 differ only in the implicit receiver
//! and the names of its parameters. Both install the same dictionary.
use super::super::super::aliases::{after_path, atomic, ungroup_source};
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

fn projection(
    ty: ResultType,
    vars: &HashMap<String, usize>,
    values: &HashMap<String, usize>,
    head: &Node,
) -> Check<Output> {
    match &ty {
        ResultType::Param(name) if values.contains_key(name) => Ok(Output::Child(values[name])),
        _ => column(ty, vars, head).map(Output::Direct),
    }
}

// A method receiver is an irrefutable name binding (§3b.1–2, §6.1).
// Resolve visible nullary constructors at the written receiver, just as
// for the additional argument. Keep the existing wildcard diagnostic
// at the enclosing pattern.
fn receiver_name(
    site: &Node,
    argument_name: &impl Fn(&Node) -> Check<Option<String>>,
) -> Check<String> {
    Ok(argument_name(site)?.unwrap_or_else(|| "_".into()))
}

// The projected pair's existing bare-pattern path is checked again by
// the formal checker. Keep its diagnostics for already supported syntax;
// a group newly lowered here must not mistake a literal or a constructor
// for the name of a parameter.
fn projected_argument_name(
    pat: &Node,
    argument_name: &impl Fn(&Node) -> Check<Option<String>>,
) -> Check<String> {
    let inner = super::super::super::branch::decision::pattern::ungroup(pat);
    let binder = one(&inner, K::IdentifierPattern)?;
    if &inner == pat {
        identifier(&binder)
    } else {
        Ok(argument_name(&binder)?.unwrap_or_else(|| "_".into()))
    }
}

fn parameters(ty: &Node, fields: &Shape) -> Check<HashMap<String, usize>> {
    let mut vars = HashMap::new();
    for arg in after_path(ty) {
        if arg.kind() != K::TypeApplyArgument {
            return Err(unsupported(&arg));
        }
        let name = parameter(&arg)?;
        if vars.insert(name, vars.len()).is_some() {
            return Err(unsupported(&arg));
        }
    }
    if vars.len() != fields.vars.len() {
        return Err(error(ty, Cause::Arity));
    }
    Ok(vars)
}

impl Catalog {
    // §6.3. An associated result can mention a nominal type that
    // implements no role. Its parameters must still be comparable.
    pub(in super::super) fn register_shape(&mut self, owner: &str, fields: &Shape) {
        let id = self.layout_names.len();
        self.layout_names.push(owner.into());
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
        }
        // A parameter under list is invariant. Keep the marker in the
        // nominal layout so an alias does not erase the list center.
        let mut list_slots = Vec::new();
        let mut collection_invariance = Vec::new();
        if !fields.collections.is_empty() {
            collection_invariance.resize(fields.vars.len(), false);
            for (name, _) in &fields.ordered {
                let Some((path, i)) = fields.collections.get(&fields.types[name]) else {
                    continue;
                };
                collection_invariance[*i] |= path
                    .iter()
                    .any(|t| matches!(t, product::Collection::List(_)));
                // Command dispatch projects a direct list field only.
                if let [product::Collection::List(ty)] = path.as_slice()
                    && identifier(ty).as_deref() == Ok("list")
                {
                    list_slots.resize_with(fields.vars.len(), Vec::new);
                    list_slots[*i].push(name.clone());
                }
            }
            if !list_slots.is_empty() {
                for (name, _) in &fields.ordered {
                    if let Ok(i) = fields.parameter_index(name) {
                        parameters[i].push(name.clone());
                    }
                }
            }
        }
        let arrows = fields.types.values().any(|ty| {
            ty.last_child()
                .is_some_and(|t| t.kind() == K::TypeArrowTail)
        });
        // A type in an enum payload is produced by projection. If a
        // stored function also consumes it, widening the nominal slot
        // alone could pass a key the saved function cannot accept.
        let mut negative_inputs = Vec::new();
        if arrows && !fields.applied_enums.is_empty() {
            for ty in fields.types.values() {
                let mut part = ty.clone();
                while let Some(arrow) = part.last_child().filter(|n| n.kind() == K::TypeArrowTail) {
                    if let Ok(var) = acts::variable(&part)
                        && let Some(i) = fields.slot(&var)
                        && fields
                            .applied_enums
                            .values()
                            .any(|(_, slots)| slots.contains(&i))
                    {
                        negative_inputs.resize(fields.vars.len(), false);
                        negative_inputs[i] = true;
                    }
                    let Ok(next) = one(&arrow, K::TypeExpression) else {
                        break;
                    };
                    part = next;
                }
            }
        }
        let mut rows = vec![false; fields.vars.len()];
        let recursive = fields.named_struct
            && fields.types.values().any(|ty| {
                ty.descendants().any(|n| {
                    n.kind() == K::TypeExpression
                        && plain_identifier(&n) == Some(owner.rsplit("::").next().unwrap_or(owner))
                })
            });
        // Generic named records without flat columns need the declared
        // fields on both construction and projection. This includes closed
        // children whose names or aliases are resolved after this header.
        let applied = (recursive && !fields.vars.is_empty())
            || !fields.applied_enums.is_empty()
            || !fields.applied_structs.is_empty()
            || (fields.named_struct && !fields.vars.is_empty() && columns.is_none())
            || (!fields.vars.is_empty() && fields.types.values().any(kinds::applied));
        for (inner, slots) in fields.applied_structs.values() {
            for (i, &slot) in slots.iter().enumerate() {
                rows[slot] |= inner.layout.rows[i];
                if inner.layout.stores_input(i) {
                    negative_inputs.resize(fields.vars.len(), false);
                    negative_inputs[slot] = true;
                }
                if inner.layout.invariant_parameter(i) {
                    collection_invariance.resize(fields.vars.len(), false);
                    collection_invariance[slot] = true;
                }
            }
        }
        for ty in fields.types.values() {
            for row in ty.descendants().filter(|t| t.kind() == K::BracketRow) {
                for part in row.children() {
                    if let Ok(key) = acts::variable(&part)
                        && let Some(slot) = fields.slot(&key)
                    {
                        rows[slot] = true;
                    }
                }
            }
        }
        if columns.is_some()
            || (!fields.positional
                && (fields.vars.is_empty()
                    || applied
                    || arrows
                    || rows.contains(&true)
                    || !collection_invariance.is_empty()))
        {
            self.projected_fields
                .extend(fields.ordered.iter().map(|(name, _)| name.clone()));
        }
        self.layouts.insert(
            owner.to_owned(),
            Arc::new(Layout {
                id,
                fold: None,
                arity: fields.vars.len(),
                recursive,
                rows,
                arrows,
                applied,
                list_slots,
                collection_invariance,
                negative_inputs,
                equality: None,
                debug: None,
                positional: fields.positional,
                equality_needs: None,
                fields: columns,
                repeated: parameters.iter().any(|p| p.len() > 1),
                parameters,
                projected: HashMap::new(),
                entries: HashMap::new(),
            }),
        );
    }

    // Standalone impl heads may rename the enclosing type parameters.
    // Map the fresh variables by position, never by spelling.
    pub(in super::super) fn implement(
        &mut self,
        shapes: &Shapes,
        node: &Node,
        effects: &effects::Catalog,
        argument_name: &impl Fn(&Node) -> Check<Option<String>>,
    ) -> Check<()> {
        // In the Y2 spelling the receiver precedes the role name.
        // Normalize both spellings to the same dictionary.
        let (head, receiver, clauses, block) = if let Some(kind) =
            node.last_child().map(|n| n.kind())
            && matches!(
                kind,
                K::IndentedStatementBlock | K::BracedStatementBlockExpression
            )
            && let Ok([ty, description, block]) =
                children(node, [K::TypeExpression, K::ImplDescription, kind])
        {
            let head = one(&description, K::TypeExpression)?;
            (head, Some(ty), Vec::new(), Some(block))
        } else if let Ok(head) = one(node, K::TypeExpression)
            && self
                .roles
                .get(&identifier(&head)?)
                .is_some_and(|r| !r.defaults.is_empty())
        {
            (head, None, Vec::new(), None)
        } else {
            let (head, clauses, block) = conditions::parts(node)?;
            (head, None, clauses, Some(block))
        };
        let role = identifier(&head)?;
        self.open_display(&role);
        if self.type_roles.contains(&role) {
            let ty = match receiver {
                Some(ty) if head.first_child().is_none() => ty,
                None => one(&one(&head, K::TypeApplyArgument)?, K::TypeExpression)?,
                _ => return Err(unsupported(&head)),
            };
            if !clauses.is_empty() || !atomic(&ty) {
                return Err(unsupported(&head));
            }
            let owner = self.owner_name(&ty)?;
            self.type_roles
                .collect(role, owner, head, block.ok_or_else(|| unsupported(node))?);
            return Ok(());
        }
        if self
            .roles
            .get(&role)
            .is_some_and(|r| r.signature.unary.is_some())
        {
            let inputs = match receiver {
                Some(ty) if head.first_child().is_none() => (ty, None),
                Some(_) => return Err(unsupported(&head)),
                None => roles::inputs(&head)?,
            };
            let (ty, named) = inputs;
            let ty = ungroup_source(ty);
            let ty = self.aliases.declared_at(&ty).unwrap_or(ty);
            if let Ok(row) = one(&ty, K::NamedRecordType) {
                let (key, vars) = receivers::record_head(&row)?;
                return self.install_unary(
                    (&head, block.as_ref(), clauses),
                    effects,
                    key,
                    &vars,
                    named,
                    argument_name,
                );
            }
            let owner = self.owner_name(&ty)?;
            if self.standard_display && role == "Display" && !shapes.contains_key(&owner) {
                return Err(unsupported(&ty));
            }
            let (key, vars) = if let Some(fields) = shapes.get(&owner) {
                let layout = &self.layouts[&owner];
                (
                    ReceiverKey::Nominal(layout.id, owner.into()),
                    parameters(&ty, fields)?,
                )
            } else if owner == "list" {
                // §6.2. A closed list head is selected by its element
                // type, including the identity of a nominal element.
                let item = one(&one(&ty, K::TypeApplyArgument)?, K::TypeExpression)?;
                let element = self.closed_element(&item)?;
                self.list_keys = true;
                (ReceiverKey::List(element), HashMap::new())
            } else {
                (
                    ReceiverKey::Scalar(primitive(&self.aliases, &ty)?),
                    HashMap::new(),
                )
            };
            return self.install_unary(
                (&head, block.as_ref(), clauses),
                effects,
                key,
                &vars,
                named,
                argument_name,
            );
        }
        let block = block.ok_or_else(|| unsupported(node))?;
        let mut args = head.children();
        let mut ty = if let Some(ty) = receiver {
            ty
        } else {
            let receiver = args
                .next()
                .filter(|a| a.kind() == K::TypeApplyArgument)
                .ok_or_else(|| unsupported(&head))?;
            one(&receiver, K::TypeExpression)?
        };
        if let Ok(group) = one(&ty, K::ParenthesizedTypeGroup) {
            ty = one(&group, K::TypeExpression)?;
        }
        ty = self.aliases.declared_at(&ty).unwrap_or(ty);
        let owner = self.owner_name(&ty)?;
        if self.standard_eq(&role)
            && (owner == "list"
                || owner == "opt" && self.option_owner.is_some() && !shapes.contains_key(&owner))
            && args.next().is_none()
        {
            // §6.2. The standard conditional instance already owns this
            // head. A written specialization cannot silently replace it.
            one(&one(&ty, K::TypeApplyArgument)?, K::TypeExpression)?;
            return Err(error(&block, Cause::Ambiguous("Eq".into())));
        }
        if !shapes.contains_key(&owner)
            && let Ok(base) = primitive(&self.aliases, &ty)
            && let Some(arg) = args.next().filter(|n| n.kind() == K::TypeApplyArgument)
            && args.next().is_none()
        {
            return self.install_ready(
                base.name(),
                Keyed::Scalar(base),
                &HashMap::new(),
                (&head, &block, clauses),
                effects,
                (one(&arg, K::TypeExpression)?, None),
                argument_name,
            );
        }
        let fields = shapes
            .get(&owner)
            .ok_or_else(|| error(&ty, Cause::Unknown(owner.clone())))?;
        let vars = parameters(&ty, fields)?;
        let name = identifier(&head)?;
        if self.standard_eq(&name) && args.next().is_none() {
            return self.install_equality(&owner, &vars, clauses, &block);
        }
        if self.fold && name == "Fold" && !self.roles.contains_key(&name) && args.next().is_none() {
            if !clauses.is_empty() {
                return Err(unsupported(node));
            }
            return self.attach_fold(&owner, fields, &block, &vars);
        }
        let key = args
            .next()
            .filter(|a| a.kind() == K::TypeApplyArgument)
            .ok_or_else(|| unsupported(&head))?;
        if args.next().is_some() {
            return Err(unsupported(&head));
        }
        self.install(
            &owner,
            fields,
            &vars,
            (&head, &block, clauses),
            effects,
            (one(&key, K::TypeExpression)?, None),
            argument_name,
        )
    }

    pub(in super::super) fn attach(
        &mut self,
        owner: &str,
        fields: &Shape,
        node: &Node,
        effects: &effects::Catalog,
        argument_name: &impl Fn(&Node) -> Check<Option<String>>,
    ) -> Check<()> {
        let (head, clauses, block) = conditions::parts(node)?;
        let name = identifier(&head)?;
        self.open_display(&name);
        if self.type_roles.contains(&name) {
            if !clauses.is_empty() || head.first_child().is_some() {
                return Err(unsupported(&head));
            }
            self.type_roles.collect(name, owner.into(), head, block);
            return Ok(());
        }
        if self
            .roles
            .get(&name)
            .is_some_and(|r| r.signature.unary.is_some())
        {
            if head.first_child().is_some() {
                return Err(unsupported(&head));
            }
            let key = ReceiverKey::Nominal(self.layouts[owner].id, owner.into());
            return self.install_unary(
                (&head, Some(&block), clauses),
                effects,
                key,
                &fields.vars,
                None,
                argument_name,
            );
        }
        if self.standard_eq(&name) && head.first_child().is_none() {
            return self.install_equality(owner, &fields.vars, clauses, &block);
        }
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
            argument_name,
        )
    }

    fn closed_element(&self, ty: &Node) -> Check<Upper> {
        match self.nominal_key(ty)? {
            Some(id) => Ok(Upper::Nominal(id)),
            None => Ok(Upper::Scalar(primitive(&self.aliases, ty)?)),
        }
    }

    fn install(
        &mut self,
        owner: &str,
        fields: &Shape,
        vars: &HashMap<String, usize>,
        site: (&Node, &Node, Vec<Node>),
        effects: &effects::Catalog,
        input: (Node, Option<Node>),
        argument_name: &impl Fn(&Node) -> Check<Option<String>>,
    ) -> Check<()> {
        let (head, block, clauses) = site;
        if !self.type_roles.is_empty()
            && self
                .roles
                .get(&identifier(head)?)
                .is_some_and(|r| r.signature.projection.is_some())
        {
            if !vars.is_empty() {
                return Err(unsupported(head));
            }
            self.type_roles.defer(owner, head, block, clauses, input);
            return Ok(());
        }
        self.install_ready(
            owner,
            Keyed::Record(fields),
            vars,
            (head, block, clauses),
            effects,
            input,
            argument_name,
        )
    }

    pub(super) fn install_ready(
        &mut self,
        owner: &str,
        target: Keyed<&Shape>,
        vars: &HashMap<String, usize>,
        (head, block, mut clauses): (&Node, &Node, Vec<Node>),
        effects: &effects::Catalog,
        (input, named): (Node, Option<Node>),
        argument_name: &impl Fn(&Node) -> Check<Option<String>>,
    ) -> Check<()> {
        let name = identifier(head)?;
        // Use the standard Index signature checked in build/index.rs
        // unless a declaration in this module already owns the name.
        if self.index && name == "Index" && !self.roles.contains_key(&name) {
            self.roles.insert(
                name.clone(),
                Role {
                    access: RoleAccess::Members(Access::Open),
                    parents: Default::default(),
                    methods: HashMap::from([("index".into(), Contract::default())]),
                    defaults: Vec::new(),
                    signature: Arc::new(Signature {
                        id: INDEX,
                        name: name.clone(),
                        output: Some("value".into()),
                        projection: None,
                        rows: Vec::new(),
                        unary: None,
                    }),
                    instances: Vec::new(),
                    default: None,
                },
            );
        }
        let mut statements = acts::statements(block).peekable();
        while let Some(c) = statements.next_if(|s| s.kind() == K::WhereClause) {
            clauses.push(c);
        }
        let conditions =
            conditions::Conditions::read(self, effects, vars, clauses.into_iter(), head, None)?;
        let role = self
            .roles
            .get(&name)
            .ok_or_else(|| error(head, Cause::Unknown(name)))?;
        let input = one(&input, K::ParenthesizedTypeGroup)
            .and_then(|group| one(&group, K::TypeExpression))
            .unwrap_or(input);
        let key = if let Ok(arg) = one(&input, K::TypeApplyArgument) {
            let layout = self
                .layouts
                .get(&self.owner_name(&input)?)
                .filter(|l| {
                    l.arity == 1
                        && l.in_list(0)
                        && l.list_slots[0].len() == 1
                        && l.parameters[0].is_empty()
                })
                .ok_or_else(|| unsupported(&input))?;
            let ty = one(&arg, K::TypeExpression)?;
            let element = self.closed_element(&ty)?;
            self.list_keys = true;
            InputKey::ListField(layout.id, element)
        } else if let Some(id) = self.nominal_key(&input)? {
            InputKey::Nominal(id)
        } else {
            InputKey::Fixed(primitive(&self.aliases, &input)?)
        };
        let ((out, rows), members) =
            role.answers(self, effects, head, statements, named, (vars, &conditions))?;
        let needs: Arc<[Need]> = conditions.needs.into();
        let output = if let Some(p) = &role.signature.projection {
            self.type_roles.lookup(p, owner, head)?
        } else {
            out.ok_or_else(|| unsupported(head))?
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
            let receiver = receiver_name(&this, argument_name)?;
            // A key input is a single ordinary method parameter (§3b.1,
            // §6.3), even when its body can lower to a direct projection.
            let arg =
                super::super::super::branch::decision::pattern::ungroup(&one(&arg, K::Pattern)?);
            let binder = one(&arg, K::IdentifierPattern)?;
            let argument = argument_name(&binder)?.unwrap_or_else(|| "_".into());
            if argument == receiver || receiver == "_" {
                return Err(unsupported(&pat));
            }
            let label = identifier(&method)?;
            let Some(declared) = role.member(&label, &method, &self.bands) else {
                return Err(error(&method, Cause::Unknown(label)));
            };
            let body = rhs.ok_or_else(|| unsupported(&pat))?;
            let projection = children(&body, [K::IdentifierExpression, K::FieldTail])
                .ok()
                .filter(|[base, _]| identifier(base).is_ok_and(|n| n == receiver));
            let mut direct = None;
            // The direct projection shortcut only knows scalar and
            // parameter columns. Check structural results in the same
            // graph as every other method body.
            if let Keyed::Record(fields) = target
                && let Some([_, field]) = projection
                && !declared.wrapper.as_ref().is_some_and(|c| c.arity > 1)
                && let Output::Direct(_) = output
            {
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
                    second: None,
                    input: match target {
                        Keyed::Record(_) => Input::Key(key),
                        Keyed::Scalar(base) => Input::ScalarKey(base, key),
                    },
                    receiver_input: false,
                    ordinary: None,
                    wrapper: declared.wrapper.clone(),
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
        let entries = match target {
            Keyed::Record(_) => {
                let layout = self
                    .layouts
                    .get_mut(owner)
                    .ok_or_else(|| error(head, Cause::Unknown(owner.to_owned())))?;
                let layout = Arc::make_mut(layout);
                if role.signature.projection.is_some() {
                    let ty = match output {
                        Output::Direct(Column::Fixed(b)) => Upper::Scalar(b),
                        Output::Nominal(id) => Upper::Nominal(id),
                        _ => return Err(unsupported(head)),
                    };
                    layout.projected.insert(role.signature.id, ty);
                }
                &mut layout.entries
            }
            Keyed::Scalar(base) => self.scalar_methods.entries(base),
        };
        entries
            .entry((role.signature.id, key))
            .and_modify(|slot| *slot = None)
            .or_insert(Some(Dictionary {
                output: Some(output),
                bodies,
                needs,
                rows: rows.into(),
            }));
        Ok(())
    }
}

impl Role {
    // §2.2 and §6.2. An impl cannot name a member that its band does not
    // see. The body of a default comes from the declaring band.
    fn member(&self, name: &str, site: &Node, bands: &Bands) -> Option<&Contract> {
        self.methods
            .get(name)
            .filter(|contract| contract.access.reaches(site, bands))
    }

    fn answers(
        &self,
        catalog: &Catalog,
        effects: &effects::Catalog,
        head: &Node,
        statements: impl Iterator<Item = Node>,
        named: Option<Node>,
        (vars, conditions): (&HashMap<String, usize>, &conditions::Conditions),
    ) -> Check<roles::Members<(Option<Output>, Vec<Row>)>> {
        let (mut outputs, mut members) = roles::declarations(statements)?;
        if !catalog.results.is_empty() {
            members.retain(|(pat, _)| result_members::has_receiver(pat));
        }
        if !self.defaults.is_empty() {
            defaults::supply(&self.defaults, &mut members)?;
        }
        let rows = self
            .signature
            .bind_rows(effects, head, &mut outputs, &conditions.rows)?;
        let Some(output) = &self.signature.output else {
            if let Some(extra) = outputs.first().or(named.as_ref()) {
                return Err(error(extra, Cause::Unknown(identifier(extra)?)));
            }
            return Ok(((None, rows), members));
        };
        if let Some(extra) = outputs
            .iter()
            .find(|t| identifier(t).is_ok_and(|name| &name != output))
        {
            return Err(error(extra, Cause::Unknown(identifier(extra)?)));
        }
        let decl = outputs.pop();
        if named.is_some() && decl.is_some() {
            return Err(error(head, Cause::Duplicate(output.clone())));
        }
        let out = if let Some(ty) = named.or(decl) {
            let label = identifier(&ty)?;
            if &label != output {
                return Err(error(&ty, Cause::Unknown(label)));
            }
            let ty = ungroup_source(one(&ty, K::TypeExpression)?);
            let ty = if atomic(&ty) {
                catalog.aliases.plain_at(&ty).unwrap_or(ty)
            } else {
                ty
            };
            if let Some(id) = catalog.nominal_key(&ty)? {
                Output::Nominal(id)
            } else if self.signature.unary.is_some()
                && let Ok(name) = catalog.owner_name(&ty)
                && matches!(name.as_str(), "array" | "list")
                && !catalog.layouts.contains_key(&name)
            {
                let arg = one(&ty, K::TypeApplyArgument)?;
                let item = ungroup_source(one(&arg, K::TypeExpression)?);
                let base = primitive(&catalog.aliases, &item)?;
                let kind = if name == "array" {
                    arrays::Container::Array
                } else {
                    arrays::Container::List
                };
                Output::Sequence(kind, base)
            } else {
                projection(
                    result_type(&catalog.aliases, &ty)?,
                    vars,
                    &conditions.values,
                    head,
                )?
            }
        } else {
            Output::Direct(Column::Fixed(
                self.default
                    .ok_or_else(|| error(head, Cause::Unknown(output.clone())))?,
            ))
        };
        Ok(((Some(out), rows), members))
    }
}

impl Catalog {
    fn install_unary(
        &mut self,
        (head, block, clauses): (&Node, Option<&Node>, Vec<Node>),
        effects: &effects::Catalog,
        input: ReceiverKey,
        vars: &HashMap<String, usize>,
        named: Option<Node>,
        argument_name: &impl Fn(&Node) -> Check<Option<String>>,
    ) -> Check<()> {
        if self.roles[&identifier(head)?]
            .signature
            .projection
            .is_some()
        {
            if !matches!(input, ReceiverKey::Nominal(..))
                || !vars.is_empty()
                || !clauses.is_empty()
                || named.is_some()
            {
                return Err(unsupported(head));
            }
            let block = block.ok_or_else(|| unsupported(head))?;
            self.type_roles
                .pairs
                .push((head.clone(), block.clone(), input));
            return Ok(());
        }
        self.install_unary_ready(
            (head, block, clauses),
            effects,
            input,
            vars,
            named,
            None,
            argument_name,
        )
    }

    pub(super) fn install_unary_ready(
        &mut self,
        (head, block, mut clauses): (&Node, Option<&Node>, Vec<Node>),
        effects: &effects::Catalog,
        input: ReceiverKey,
        vars: &HashMap<String, usize>,
        named: Option<Node>,
        projected: Option<Output>,
        argument_name: &impl Fn(&Node) -> Check<Option<String>>,
    ) -> Check<()> {
        let mut statements = block.into_iter().flat_map(acts::statements).peekable();
        while let Some(c) = statements.next_if(|s| s.kind() == K::WhereClause) {
            clauses.push(c);
        }
        if matches!(input, ReceiverKey::Record(_)) && !clauses.is_empty() {
            return Err(unsupported(head));
        }
        let conditions =
            conditions::Conditions::read(self, effects, vars, clauses.into_iter(), head, None)?;
        let role_name = identifier(head)?;
        let role = &self.roles[&role_name];
        let ((output, rows), members) =
            role.answers(self, effects, head, statements, named, (vars, &conditions))?;
        let needs: Arc<[Need]> = conditions.needs.into();
        let output = projected.or(output);
        let mut methods: Vec<(MemberSite, usize)> = Vec::new();
        for (pat, rhs) in members {
            let mut parts = pat.children().collect::<Vec<_>>().into_iter();
            let this = parts
                .next()
                .filter(|n| n.kind() == K::IdentifierPattern)
                .ok_or_else(|| unsupported(&pat))?;
            let method = parts
                .next()
                .filter(|n| n.kind() == K::PatternFieldTail)
                .ok_or_else(|| unsupported(&pat))?;
            let receiver = receiver_name(&this, argument_name)?;
            let label = identifier(&method)?;
            let declared = role
                .member(&label, &method, &self.bands)
                .ok_or_else(|| error(&method, Cause::Unknown(label.clone())))?;
            let second = if declared.projected_pair {
                let tail = parts
                    .next_back()
                    .filter(|n| n.kind() == K::PatternMlApplicationTail)
                    .ok_or_else(|| error(&pat, Cause::Arity))?;
                let name = projected_argument_name(&one(&tail, K::Pattern)?, argument_name)?;
                if name == receiver {
                    return Err(unsupported(&pat));
                }
                Some(name)
            } else {
                None
            };
            let argument = match (
                declared.ordinary.is_some() || declared.receiver_input || declared.projected_pair,
                parts.next(),
            ) {
                (false, None) => "_".into(),
                (true, Some(tail))
                    if tail.kind() == K::PatternMlApplicationTail && parts.next().is_none() =>
                {
                    let arg = one(&tail, K::Pattern)?;
                    let ordinary = !declared.receiver_input
                        && !declared.projected_pair
                        && declared.ordinary.is_some();
                    let single_binder =
                        ordinary || (declared.receiver_input && !declared.projected_pair);
                    // §3.4, §3b.1, §6.1. A group around a single binding does not add
                    // another parameter or alter its declared domain.
                    // This keeps commas, aliases and annotations intact.
                    let arg = if single_binder {
                        super::super::super::branch::decision::pattern::ungroup(&arg)
                    } else {
                        arg
                    };
                    // §3.3, §3b.1. Unit is an irrefutable pattern only
                    // for an already exact Unit value argument. A callback
                    // accepting Unit has a function domain, not this domain.
                    // The existing anonymous argument needs no binding;
                    // the ordinary method contract still checks the value.
                    let unit = ordinary
                        && declared.ordinary.as_ref().is_some_and(|ordinary| {
                            matches!(ordinary.shape(), effects::ArgumentShape::Value(rows::Payload::Scalar(b))
                                if b == rows::Bound::UNIT)
                        })
                        && one(&arg, K::ParenthesizedPattern)
                            .is_ok_and(|head| head.first_child().is_none() && !product::comma(&head));
                    let name = if unit {
                        "_".into()
                    } else if declared.projected_pair {
                        projected_argument_name(&arg, argument_name)?
                    } else {
                        let binder = one(&arg, K::IdentifierPattern)?;
                        if single_binder {
                            argument_name(&binder)?.unwrap_or_else(|| "_".into())
                        } else {
                            identifier(&binder)?
                        }
                    };
                    if name == receiver || receiver == "_" {
                        return Err(unsupported(&pat));
                    }
                    name
                }
                _ => return Err(error(&pat, Cause::Arity)),
            };
            if argument != "_" && second.as_ref() == Some(&argument) {
                return Err(error(&pat, Cause::Duplicate(argument)));
            }
            if methods.iter().any(|(m, _)| m.name == label) {
                return Err(error(&method, Cause::Duplicate(label)));
            }
            let site = MemberSite::read(&method).ok_or_else(|| unsupported(&method))?;
            methods.push((site, self.bodies.len()));
            if matches!(input, ReceiverKey::Record(_))
                && (declared.receiver_result || declared.receiver_input)
            {
                return Err(unsupported(head));
            }
            let result = if declared.receiver_result {
                match input {
                    ReceiverKey::Scalar(b) => Output::Direct(Column::Fixed(b)),
                    _ => Output::Receiver,
                }
            } else {
                declared
                    .value
                    .map(|b| Output::Direct(Column::Fixed(b)))
                    .or(output)
                    .ok_or_else(|| unsupported(head))?
            };
            // Keep the usual numeric conversions in both machines. A
            // parameterized receiver instead shares the complete value.
            let ordinary = match input {
                ReceiverKey::Scalar(b) if declared.receiver_input => {
                    Some(Rc::new(effects::MethodArgument::scalar(b)))
                }
                _ => declared.ordinary.clone(),
            };
            self.bodies.push(Rc::new(Body {
                owner: input.name().into(),
                receiver,
                argument,
                second,
                receiver_input: declared.receiver_input && ordinary.is_none(),
                ordinary,
                input: match input {
                    ReceiverKey::Scalar(b) => Input::Receiver(b),
                    ReceiverKey::List(element) => Input::List(element),
                    ReceiverKey::Record(ref names) => Input::Record(names.clone()),
                    ReceiverKey::Nominal(..) => Input::Nominal,
                },
                wrapper: None,
                output: result,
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
                expr: rhs.ok_or_else(|| unsupported(&pat))?,
                checked: Default::default(),
            }));
        }
        if methods.len() != role.methods.len() {
            return Err(mismatch(head));
        }
        let rows: Arc<[Row]> = rows.into();
        if let ReceiverKey::Nominal(_, name) = &input {
            let bodies = methods
                .iter()
                .map(|(m, id)| (m.name.clone(), Method::Computed(*id)))
                .collect();
            Arc::make_mut(self.layouts.get_mut(name.as_ref()).unwrap())
                .entries
                .entry((role.signature.id, InputKey::Unary))
                .and_modify(|slot| *slot = None)
                .or_insert(Some(Dictionary {
                    output,
                    bodies,
                    needs,
                    rows: rows.clone(),
                }));
        }
        let role = self.roles.get_mut(&role_name).unwrap();
        role.instances.push(UnaryInstance {
            input,
            output,
            rows,
            methods,
        });
        Ok(())
    }
}
