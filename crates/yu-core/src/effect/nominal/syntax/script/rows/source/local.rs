//! §4.7. Open the quantified part of a local binding at each use.
use super::*;
use crate::inference::{Instantiation, ValuePrefix};
use std::cell::OnceCell;

// The declarations of one local group see the same enclosing
// bindings. Only probe if a capture needs more shape information.
// Read paths on demand from that single probe until the group closes.
type Owners = OnceCell<Option<Box<Graph>>>;

fn capture_owner(g: &mut Graph, input: Id, owner: &graph::CaptureOwner) {
    use graph::CaptureOwner;
    let (owner, written_layout) = match owner {
        CaptureOwner::Direct {
            head,
            written_layout,
        } => (head, *written_layout),
        CaptureOwner::Reference => {
            // Reopen the same-center contract with fresh value and row
            // ports; the lifted argument reconnects to the original
            // captured reference, not a new cell or permission.
            g.annotate_reference(input);
            return;
        }
        CaptureOwner::Sequence(kind, item) => {
            let center = g.capture_sequence(input, *kind);
            return capture_owner(g, center, item);
        }
        CaptureOwner::Fields(fields) => {
            let mut items = Product::new();
            for (name, path) in fields {
                let child = g.port();
                if let Some(path) = path {
                    capture_owner(g, child, path);
                }
                items.insert(name.clone(), child);
            }
            return g.product(input, items, false);
        }
    };
    let Some(layout) = &owner.layout else {
        return;
    };
    let shape = attached::OpenStructure {
        name: owner.name.to_string(),
        layout: layout.clone(),
        args: vec![None; layout.arity],
    };
    annotate_structure(g, input, shape, &mut HashMap::new());
    if written_layout {
        g.captured_structure_inputs.insert(input);
    }
}

// For a direct chain, strip leaves the head in place and Application
// reads exactly these siblings. A zero-width head can compare equal to
// a later occurrence during the reverse application walk. Keep that
// walk for recovery, as well as for parentheses around partial calls.
pub(super) fn direct_chain(rhs: &Node) -> Option<smallvec::SmallVec<[Node; 3]>> {
    if rhs.kind() != K::OperatorChain {
        return None;
    }
    let mut children = rhs.children();
    let head = children.next()?;
    if head.kind() == K::ParenthesizedExpression || head.text_range().is_empty() {
        return None;
    }
    let nodes: smallvec::SmallVec<[Node; 3]> = std::iter::once(head).chain(children).collect();
    // A with-body establishes its own environment before chain_parts.
    (nodes.last()?.kind() != K::WithBodyTail).then_some(nodes)
}

#[test]
fn direct_initializers_match_both_independent_readers() {
    use super::super::super::super::expressions::strip;
    let lib = Prelude::standard().unwrap();
    let src = "my a = 2\nmy b = f a 3\nmy c = (f a) b\nmy d = a + b\nmy e = []";
    let root = lib.surface(src.into()).unwrap().root;
    let mut count = 0;
    for rhs in root
        .children()
        .filter(|n| n.kind() == K::BindingStatement)
        .map(|n| n.last_child().unwrap().first_child().unwrap())
    {
        let Some(nodes) = direct_chain(&rhs) else {
            assert_eq!(
                rhs.first_child().unwrap().kind(),
                K::ParenthesizedExpression
            );
            continue;
        };
        count += 1;
        let bare = single(&strip(&rhs).unwrap()).ok();
        assert_eq!(bare.as_ref(), (nodes.len() == 1).then(|| &nodes[0]));
        let call = bindings::values::Application::read(&rhs).unwrap();
        assert_eq!(call.head, nodes[0]);
        assert_eq!(call.arguments.as_slice(), &nodes[1..]);
    }
    assert_eq!(count, 4);
}

impl Source<'_, '_> {
    // Preserve the existing definition's quantifiers across a local
    // alias or a value prefix. Members of the current SCC have no
    // published scheme and keep their monomorphic ports.
    pub(super) fn local_template(
        &mut self,
        rhs: &Node,
        direct: Option<&[Node]>,
    ) -> Option<(Rc<stored::Local>, smallvec::IntoIter<[Node; 2]>)> {
        use bindings::values::{Application, Qualified, Values, lambda_prefix, value_prefix};
        let mut call = if let Some([head, tails @ ..]) = direct {
            if !matches!(head.kind(), K::IdentifierExpression | K::LambdaExpression) {
                return None;
            }
            Application {
                head: head.clone(),
                arguments: tails.iter().cloned().collect(),
            }
        } else {
            Application::read(rhs)?
        };
        if !self.d.attached.results.is_empty()
            && let Some(local) = self.member_template(&call)
        {
            return Some((local, smallvec::SmallVec::new().into_iter()));
        }
        let scope = Values {
            driver: self.d,
            position: self.position,
            is_bound: &|name| {
                !self
                    .params
                    .get(name)
                    .is_some_and(|p| self.g.computations.contains_key(p))
            },
            named: &|key, head| {
                if let Some(i) = self.params.get(key) {
                    let local = self.g.locals.get(i)?;
                    Some((local.prefix, local.applied))
                } else {
                    let value = self.d.global_at(self.position, key, head).ok()??;
                    Some((self.d.remaining_prefix(value)?, 0))
                }
            },
        };
        let n = call.path_len();
        let (path, args) = call.arguments.split_at(n);
        let fresh = |prefix, applied| {
            (scope.apply(prefix, applied, args)? == Instantiation::Fresh).then_some(())
        };
        let name = call.head;
        let template = match name.kind() {
            K::LambdaExpression => {
                let prefix = lambda_prefix(&name, 0);
                fresh(prefix, 0)?;
                Rc::new(self.lambda_template(&name, prefix)?)
            }
            K::IdentifierExpression => {
                let key = identifier_text(&name).ok()?;
                if path.is_empty()
                    && let Some(i) = self.params.get(&key)
                {
                    let local = self.g.locals.get(i)?;
                    fresh(local.prefix, local.applied)?;
                    local.clone()
                } else {
                    // As in ordinary lookup, an ascription or projection
                    // stored on this particular name takes precedence.
                    let binding;
                    let (value, slot) = if path.is_empty() {
                        self.d.global_entry(self.position, &key, &name).ok()??
                    } else {
                        binding = scope.qualified(&name, path)?;
                        let Qualified::Binding(value, ref slot) = binding else {
                            return None;
                        };
                        (value, slot.as_deref())
                    };
                    let stored = slot
                        .and_then(|k| self.d.stored.values.get(k))
                        .or_else(|| self.d.stored.binding(value));
                    let (scheme, prefix) = if let Some(s) = stored {
                        (s.clone(), self.d.remaining_prefix(value)?)
                    } else {
                        let def = value.row_definition()?;
                        (
                            self.schedule.candidate(def)?.clone(),
                            value_prefix(&def.params),
                        )
                    };
                    fresh(prefix, 0)?;
                    Rc::new(stored::Local {
                        scheme,
                        arguments: Vec::new(),
                        prefix,
                        applied: 0,
                        lambda_value: matches!(value, Data::Function(f) if !f.params.is_empty()),
                    })
                }
            }
            _ => return None,
        };
        if n != 0 {
            call.arguments.drain(..n);
        }
        Some((template, call.arguments.into_iter()))
    }

    // A projection or call in the enclosing body can supply a
    // nominal head before its pending edges have been processed.
    // Without that head, reading a declared field in the local body
    // would impose a structural record on the original argument.
    fn capture_shapes(&mut self, scope: &Scope, g: &mut Graph, owners: &Owners) -> Option<()> {
        if scope.ports.is_empty() || !self.g.has_structures() {
            return Some(());
        }
        // Rebuild parameter slots in the lexical order of the lift.
        for (&(value, _), &input) in scope.arguments.iter().zip(&scope.inputs) {
            if !g.unconstrained(input) {
                continue;
            }
            if let Some(field) = self.g.field_uses.get(&value)
                && let Some(dot) = self.dots.get(field.projection)
                && dot.result == value
                && let Some(ty) = dot.capture_type(self.d, self.g, self.schedule)
            {
                annotate_value(self.d, g, input, ty, true)?;
            } else if let Some(owner) = owners
                .get_or_init(|| self.probe_owners())
                .as_deref()
                .and_then(|probe| probe.capture_owner(value))
            {
                capture_owner(g, input, &owner);
            }
        }
        Some(())
    }

    fn probe_owners(&mut self) -> Option<Box<Graph>> {
        // Only successful owner evidence crosses this boundary
        // (RoleAtUse.declared_fields). Keep plans, failures and
        // provisional choices private until the outer solve.
        let mut probe = self.g.probe();
        let mut schedule = Schedule {
            shape_only: true,
            frozen: self.schedule.frozen.clone(),
            ..Schedule::default()
        };
        handler::solve_body(
            self.d,
            self.locals,
            &mut probe,
            self.dots.clone(),
            &mut schedule,
        )?
        .then(|| Box::new(probe))
    }

    // Lambda lift lexical values into inputs of the same scheme used
    // for declarations. At every use the inputs are connected back
    // to the original outer ports, without running any outer code.
    fn lambda_template(&mut self, node: &Node, prefix: ValuePrefix) -> Option<stored::Local> {
        if self.in_arm || self.marker.is_some() {
            return None;
        }
        let mut g = Graph::with_casts(self.d, node);
        let mut scope = Scope::new(self.owner);
        self.capture_references(
            &mut g,
            &mut scope,
            self.params,
            &self.d.body_reads.get(self.d.link, node),
        )?;
        self.capture_shapes(&scope, &mut g, &Owners::new())?;
        let mut dots = Vec::new();
        let locals = &scope.enclosing;
        let now = g.row();
        let mut source = Source {
            marker: None,
            d: self.d,
            params: &scope.params,
            locals,
            g: &mut g,
            dots: &mut dots,
            position: self.position,
            in_arm: false,
            owner: self.owner,
            schedule: self.schedule,
        };
        let value = source.expr(node, now)?;
        let root = scope.lift(&mut g, value);
        g.members.push(root);
        if !handler::resolve(self.d, locals, &mut g, dots, self.schedule)?
            || g.selection_error.is_some()
        {
            return None;
        }
        g.check_binding_arrow_rows(self.d)
            .map_err(|e| self.schedule.invalid = Some(e))
            .ok()?;
        let scheme = Arc::new(g.generalize_closure(root, node)?);
        if !scheme.arithmetic.is_empty() {
            let plan = scheme.lambda_numbers(node, &scope.numeric_captures());
            self.g.local_numbers.push((node.last_child()?, plan));
        }
        self.g.take_plans(self.d, g);
        self.settle_captures(&scope);
        let mut local = scope.template(scheme, prefix);
        local.lambda_value = true;
        Some(local)
    }

    // The body reads a captured value in a graph of its own.
    fn settle_captures(&mut self, scope: &Scope) {
        for &(value, _) in &scope.arguments {
            self.g.settle(value);
        }
    }

    fn capture_references(
        &self,
        g: &mut Graph,
        scope: &mut Scope,
        env: &LexicalPorts,
        references: &[yu_syntax::SyntaxToken],
    ) -> Option<()> {
        for token in references {
            let alias = token.text().strip_prefix('&').map(|s| format!("${s}"));
            let name = alias.as_deref().unwrap_or(token.text());
            if bindings::local_name(token) {
                if scope.names.contains_key(name) {
                    continue;
                }
                if let Some(&port) = env.get(name) {
                    scope.capture(self.g, g, name.to_owned(), port)?;
                    continue;
                }
            }
            if !self.locals.is_empty()
                && let Some(value) = self.d.dependency_at(self.position, token)
            {
                scope.capture_member(self.g, g, self.locals, value)?;
            }
        }
        Some(())
    }

    pub(super) fn local_functions(
        &mut self,
        env: &mut LexicalPorts,
        group: &bindings::Group,
    ) -> Option<()> {
        let owners = Owners::new();
        for component in &group.components {
            let mut g = Graph::with_casts(
                self.d,
                &group.functions[component[0]].1.row_definition()?.body,
            );
            let mut scope = Scope::new(self.owner);
            let mut members = Vec::new();
            for &i in component {
                let (name, value) = &group.functions[i];
                let f = value.row_definition()?;
                members.push(f.as_ref());
                scope.names.insert(name.clone(), Rc::as_ptr(f));
            }
            for f in &members {
                self.capture_references(&mut g, &mut scope, env, &f.references)?;
            }
            self.capture_shapes(&scope, &mut g, &owners)?;
            let Component::Exported(schemes) = solve_component(
                self.d,
                &members,
                self.schedule,
                &mut g,
                Some(&scope),
                &mut recollect::Trial::Preserve,
            )?
            .map_err(|err| self.schedule.invalid = Some(err))
            .ok()?
            else {
                return None;
            };
            self.g.take_plans(self.d, g);
            self.settle_captures(&scope);
            let mut captures = None;
            for (&i, scheme) in component.iter().zip(schemes) {
                let (name, value) = &group.functions[i];
                let f = value.row_definition()?;
                if !scheme.arithmetic.is_empty() && !scope.inputs.is_empty() {
                    let names = captures.get_or_insert_with(|| scope.numeric_captures());
                    let plan = scheme.function_numbers(f, names);
                    self.g.local_numbers.push((f.body.clone(), plan));
                }
                let scheme = Arc::new(scheme);
                if scope.inputs.is_empty() {
                    let _ = f.inferred.set(scheme.clone());
                } else if scheme.dispatch.is_some() && !scheme.elements.is_empty() {
                    let _ = f.lifted.set(scheme.clone());
                }
                let mut template =
                    scope.template(scheme, bindings::values::value_prefix(&f.params));
                template.lambda_value = !f.params.is_empty();
                let port = template.capture_port(self.g);
                if let Some(Param::Pattern { node, .. }) = f.params.first() {
                    self.g
                        .captured_columns(node, port, f.params.len(), env, f.lexical_names());
                }
                self.g.locals.insert(port, Rc::new(template));
                env.insert(name, port);
                if self.d.selections.is_some()
                    && let Some(head) = editor::Members::binding_pattern(&f.body)
                        .and_then(|pattern| pattern.first_child())
                {
                    members::local(self.d, self.g, &head, port);
                }
            }
        }
        Some(())
    }
}

// Lift only outer leaves. Lexical aliases of the same leaf must see
// one argument, even when two closures capture it under different names.
pub(super) struct Scope {
    pub owner: usize,
    params: LexicalPorts,
    names: HashMap<String, *const Definition>,
    pub enclosing: HashMap<*const Definition, Id>,
    pub(super) inputs: Vec<Id>,
    arguments: Vec<(Id, Option<Id>)>,
    ports: HashMap<Id, Id>,
}

impl Scope {
    fn new(owner: usize) -> Self {
        Self {
            owner,
            params: LexicalPorts::new(),
            names: HashMap::new(),
            enclosing: HashMap::new(),
            inputs: Vec::new(),
            arguments: Vec::new(),
            ports: HashMap::new(),
        }
    }

    fn capture_member(
        &mut self,
        outer: &Graph,
        g: &mut Graph,
        members: &HashMap<*const Definition, Id>,
        value: &Data,
    ) -> Option<()> {
        if let Some(f) = value.row_definition()
            && let Some(&port) = members.get(&Rc::as_ptr(f))
        {
            let input = self.input(outer, g, port)?;
            self.enclosing.insert(Rc::as_ptr(f), input);
        }
        Some(())
    }

    fn capture(&mut self, outer: &Graph, g: &mut Graph, name: String, value: Id) -> Option<()> {
        if self.params.contains_key(&name) {
            return Some(());
        }
        let input = if let Some(template) = outer.locals.get(&value) {
            let mut local = template.as_ref().clone();
            for (id, row, _) in &mut local.arguments {
                let port = self.input(outer, g, *id)?;
                if let Some(r) = row {
                    if outer.computations.get(id) != Some(r) {
                        return None;
                    }
                    *r = *g.computations.get(&port)?;
                }
                *id = port;
            }
            let id = local.capture_port(g);
            g.locals.insert(id, Rc::new(local));
            id
        } else if outer.general_empty.contains(&value) {
            let id = g.empty_literal();
            g.general_empty.insert(id);
            id
        } else {
            self.input(outer, g, value)?
        };
        self.params.insert(name, input);
        Some(())
    }

    fn input(&mut self, outer: &Graph, g: &mut Graph, value: Id) -> Option<Id> {
        if let Some(&port) = self.ports.get(&value) {
            return Some(port);
        }
        let input = g.port();
        if let Some((target, owner)) = g.capture_input(outer, value, input) {
            capture_owner(g, target, &owner);
        }
        let row = outer.computations.get(&value).copied();
        if let Some(action) = row {
            // §5.4. A capture keeps the original grants, including the
            // separate paths of a join. Only a read forces the argument.
            for path in outer.paths(&action) {
                let r = g.row();
                if let Some(grant) = outer.grants.get(path) {
                    g.grants.insert(r, grant.clone());
                } else {
                    g.opened.insert(r, outer.opened.get(path)?.clone());
                }
                g.add_action(input, r);
            }
        }
        self.inputs.push(input);
        self.arguments.push((value, row));
        self.ports.insert(value, input);
        Some(input)
    }

    pub fn extend(&self, params: &mut LexicalPorts, locals: &HashMap<*const Definition, Id>) {
        for (name, f) in &self.names {
            if !params.contains_key(name) {
                params.insert(name, locals[f]);
            }
        }
        for (name, &value) in self.params.iter() {
            if !params.contains_key(name) {
                params.insert(name, value);
            }
        }
    }

    pub fn lift(&self, g: &mut Graph, mut root: Id) -> Id {
        for &input in self.inputs.iter().rev() {
            let latent = g.row();
            root = g.arrow(input, root, latent);
        }
        root
    }

    fn numeric_captures(&self) -> Vec<Option<&str>> {
        // Several names may denote one lifted input. Pick a stable direct
        // alias. A reference through another closure has no local name.
        let mut names = HashMap::<Id, &str>::new();
        for (name, &port) in self.params.iter() {
            names
                .entry(port)
                .and_modify(|n| *n = (*n).min(name))
                .or_insert(name);
        }
        self.inputs
            .iter()
            .zip(&self.arguments)
            .map(|(input, (_, row))| {
                if row.is_some() {
                    None
                } else {
                    names.get(input).copied()
                }
            })
            .collect()
    }

    fn template(&self, scheme: Arc<Scheme>, prefix: ValuePrefix) -> stored::Local {
        stored::Local {
            scheme,
            arguments: self.arguments.iter().map(|&(x, r)| (x, r, None)).collect(),
            prefix,
            applied: 0,
            lambda_value: false,
        }
    }
}

impl stored::Local {
    // Only real references instantiate the parameters of a quantified
    // function. A capture-free definition needs a name, not an extra
    // copy of its dictionaries with no caller to supply their inputs.
    pub(super) fn capture_port(&self, g: &mut Graph) -> Id {
        if let Some(captures) = &self.scheme.captures {
            captures.keep_limits(g);
        }
        if self.arguments.is_empty() {
            return g.port();
        }
        let ops = g.operators.len();
        let port = self.instantiate(g);
        g.operators.truncate(ops);
        port
    }
}

impl Graph {
    // Buffered argument ports belong to the inner graph. Freeze their
    // calling convention before releasing that graph.
    pub(super) fn take_plans(&mut self, d: &Driver<'_>, mut source: Self) {
        self.take_uses(&mut source);
        self.take_constructions(&mut source);
        self.top_lists.extend(source.take_top_lists());
        self.top_cells.append(&mut source.top_cells);
        if source.result_calls.is_some() || source.local_result_plans.is_some() {
            self.local_result_plans
                .get_or_insert_default()
                .extend(source.take_result_plans(d));
        }
        self.inner_representations
            .extend(source.take_representations());
        super::super::graph::merge_float_cells(&mut self.float_cells, source.float_cells.drain());
        source.resolve_column_plans(d);
        self.column_plans.extend(source.column_plans);
        self.inner_calls.extend(source.inner_calls);
        self.inner_fixed_roles.extend(source.inner_fixed_roles);
        self.lambda_slots.extend(source.lambda_slots);
        self.local_numbers.extend(source.local_numbers);
        self.field_checks.extend(source.field_checks);
        self.reference_checks.extend(source.reference_checks);
        self.enum_lists.extend(source.enum_lists);
        self.binding_arrows.extend(source.binding_arrows);
        self.local_groups.extend(source.local_groups);
        self.plans.extend(source.plans);
        self.methods.extend(source.methods);
        self.display_sites.extend(source.display_sites);
        self.keyed_sites.extend(source.keyed_sites);
        self.operand_sites.extend(source.operand_sites);
        self.callback_inputs.extend(source.callback_inputs);
        self.receiver_sites.extend(source.receiver_sites);
        self.settled_buffers.extend(source.settled_buffers);
        self.settled_buffers.extend(
            source
                .buffered
                .into_iter()
                .map(|(site, formal)| (site, source.computations.contains_key(&formal))),
        );
        #[cfg(test)]
        self.prerequisite_reports
            .extend(source.prerequisite_reports);
    }
}

impl Source<'_, '_> {
    pub(super) fn field_definition(&mut self, f: &Rc<Definition>) -> Option<Id> {
        if let Some(scheme) = f.inferred.get() {
            return Some(scheme.instantiate(self.g));
        }
        if f.recursive.get() || f.receiver.is_some() || f.module_binding {
            return None;
        }
        let mut g = Graph::with_casts(self.d, &f.body);
        let mut scope = Scope::new(self.owner);
        self.capture_references(&mut g, &mut scope, self.params, &f.references)?;
        self.capture_shapes(&scope, &mut g, &Owners::new())?;
        let Component::Exported(mut schemes) = solve_component(
            self.d,
            &[f],
            self.schedule,
            &mut g,
            Some(&scope),
            &mut recollect::Trial::Preserve,
        )?
        .ok()?
        else {
            return None;
        };
        self.settle_captures(&scope);
        let template = scope.template(
            Arc::new(schemes.pop()?),
            bindings::values::value_prefix(&f.params),
        );
        Some(template.instantiate(self.g))
    }
}
