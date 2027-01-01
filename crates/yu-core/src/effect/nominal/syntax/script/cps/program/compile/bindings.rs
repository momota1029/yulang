//! §2.1. Allocate recursive names before entering any function body.
//! Values have a separate initialization step, in source order.
use super::*;
use crate::effect::nominal::syntax::{binders, modules};

pub(super) struct Definition {
    pub(super) name: String,
    pub(super) params: Vec<Param>,
    pub(super) body: Node,
    pub(super) ty: Option<Shape>,
    pattern: Option<Node>,
    aliases: Vec<String>,
}

pub(super) struct Param {
    name: String,
    pub(super) delayed: bool,
    pub(super) visible: Vec<String>,
    payloads: PayloadGrants,
    pattern: Option<Node>,
    pub(super) ty: Option<Shape>,
}

impl Param {
    // A plain tuple of names on a checked argument only projects its
    // fields. It has no defaults, conversions, or branch to execute when
    // this argument arrives before the others. Keep all other stages.
    fn finishes_stage(&self) -> bool {
        use crate::effect::nominal::syntax::script::product;
        let Some(pattern) = &self.pattern else {
            return false;
        };
        self.ty.is_some()
            || self.delayed
            || !self.payloads.is_empty()
            || !self.visible.is_empty()
            || pattern.kind() != K::ParenthesizedPattern
            || !product::comma(pattern)
            || !pattern.children().all(|p| {
                let mut parts = p.children();
                p.kind() == K::Pattern
                    && parts.next().is_some_and(|id| {
                        id.kind() == K::IdentifierPattern
                            && plain_identifier(&id).is_some_and(|n| !matches!(n, "true" | "false"))
                    })
                    && parts.next().is_none()
            })
    }

    pub(super) fn transparent() -> Self {
        let mut p = Self::name("_");
        p.visible.push("_".into());
        p
    }

    pub(super) fn name(name: &str) -> Self {
        Self {
            name: name.into(),
            delayed: false,
            visible: Vec::new(),
            payloads: Box::default(),
            pattern: None,
            ty: None,
        }
    }

    pub(super) fn read(c: &mut Compiler<'_>, node: Node) -> Check<Self> {
        if let Ok(g) = one(&node, K::ParenthesizedPattern)
            && acts::empty_call(&g).is_ok()
        {
            return Ok(Self::name("_"));
        }
        let pat = parameter_pattern(node.clone()).ok_or_else(|| unsupported(&node))?;
        if c.facts.scalar_bindings.contains_key(&pat) {
            let mut p = Self::name("_");
            p.pattern = Some(pat);
            return Ok(p);
        }
        let mut ns = pat.children();
        let head = ns.next().ok_or_else(|| unsupported(&pat))?;
        let mut param = match head.kind() {
            K::IdentifierPattern => Self::name(&binding_name(&head)?),
            K::ListPattern => {
                use crate::effect::nominal::syntax::script::bindings::whole_list_binding;
                // The ordinary checker has demanded a list and resolved
                // the binder. No range test or copy belongs in this path.
                match whole_list_binding(&head)? {
                    Some(id) => Self::name(&identifier(&id)?),
                    None => Self::name("_"),
                }
            }
            K::ParenthesizedPattern | K::RecordPattern => {
                let mut p = Self::name("_");
                p.pattern = Some(head);
                p
            }
            _ => return Err(unsupported(&head)),
        };
        if let Some(ann) = ns.next() {
            if ann.kind() == K::PatternAlternationTail && param.pattern.is_some() {
                // The ordinary source checker established a total
                // tuple choice. Retain the whole disjunction, not
                // just its first head; the argument is never consumed
                // by an individual alternative.
                param.pattern = Some(pat.clone());
                return Ok(param);
            }
            if ann.kind() == K::PatternAliasTail {
                param.pattern = Some(pat.clone());
                return Ok(param);
            }
            if ann.kind() != K::PatternTypeAnnotation || ns.next().is_some() {
                return Err(unsupported(&ann));
            }
            let ty = one(&ann, K::TypeExpression)?;
            // A grouped callback has the same permission as its original
            // codomain, not a product-component grant or evaluation row.
            let ty =
                crate::effect::nominal::syntax::script::product::transparent_type_group(&ty, false)
                    .filter(|inner| {
                        inner
                            .last_child()
                            .is_some_and(|tail| tail.kind() == K::TypeArrowTail)
                    })
                    .unwrap_or(ty);
            param.ty = c.argument_shape(&ty, 0)?;
            if ty.first_child().is_some() {
                param.payloads = c.parameter_grants(&ty)?;
            }
            // The evaluation row of a computation and the codomain
            // row of a callback are the two sites that grant access.
            let row = ty
                .first_child()
                .filter(|r| r.kind() == K::BracketRow)
                .or_else(|| {
                    let arrow = ty.children().find(|n| n.kind() == K::TypeArrowTail)?;
                    arrow
                        .first_child()?
                        .first_child()
                        .filter(|r| r.kind() == K::BracketRow)
                });
            if let Some(row) = row {
                param.visible = visible(&row)?;
            }
            param.delayed = ty.first_child().is_some_and(|x| x.kind() == K::BracketRow);
        }
        Ok(param)
    }
}

impl Definition {
    fn link(&mut self, link: &Link, i: usize, n: &Node) -> Check<()> {
        if self.pattern.is_some() && link.at(i).projected() {
            return Ok(());
        }
        if self.pattern.is_some()
            || !self.aliases.is_empty()
            || self.name.starts_with(['$', '&'])
            || self.name == "_"
        {
            return Err(unsupported(n));
        }
        self.name = link.at(i).binding_key(&self.name);
        Ok(())
    }

    pub(super) fn read(c: &mut Compiler<'_>, item: &Node) -> Check<Self> {
        Self::header(c, item, false)
    }

    pub(super) fn header(c: &mut Compiler<'_>, item: &Node, method: bool) -> Check<Self> {
        let [header, rhs] = children(item, [K::BindingHeader, K::BindingBody])?;
        let pat = one(&header, K::Pattern)?;
        if !method && c.facts.scalar_bindings.contains_key(&pat) {
            let body = rhs
                .first_child()
                .filter(|n| n.next_sibling().is_none())
                .ok_or_else(|| unsupported(&rhs))?;
            return Ok(Self {
                name: "_".into(),
                params: Vec::new(),
                body,
                ty: None,
                pattern: Some(pat),
                aliases: Vec::new(),
            });
        }
        let mut parts = pat.children();
        let id = parts.next().ok_or_else(|| unsupported(&pat))?;
        let (name, mut pattern) = match id.kind() {
            K::IdentifierPattern => (binding_name(&id)?, None),
            K::ParenthesizedPattern if let Ok(name) = binding_name(&id) => (name, None),
            K::ParenthesizedPattern | K::RecordPattern => ("_".to_string(), Some(id.clone())),
            K::ListPattern => ("_".to_string(), Some(pat.clone())),
            _ => return Err(unsupported(&id)),
        };
        let mut ty = if c.facts.float_cells.get(&id) == Some(&true) {
            Some(Shape::Number(Base::Float))
        } else {
            None
        };
        let mut params = Vec::new();
        let mut aliases = Vec::new();
        if method {
            if pattern.is_some()
                || !parts
                    .next()
                    .is_some_and(|n| n.kind() == K::PatternFieldTail)
            {
                return Err(unsupported(&header));
            }
            params.push(Param::name(&name));
        }
        for part in parts {
            match part.kind() {
                K::PatternMlApplicationTail | K::PatternCallTail => {
                    if acts::empty_call(&part).is_ok() {
                        params.push(Param::name("_"));
                    } else {
                        for arg in part.children() {
                            if arg.kind() != K::Pattern {
                                return Err(unsupported(&arg));
                            }
                            params.push(Param::read(c, arg)?);
                        }
                    }
                }
                // The entire list pattern, including its annotation and aliases,
                // is checked against the same RHS by destructure.
                K::PatternAliasTail | K::PatternTypeAnnotation if id.kind() == K::ListPattern => (),
                K::PatternAliasTail if pattern.is_some() => {
                    // An alias observes the whole subject. Retain the complete
                    // pattern so bind_result will not reuse its tuple slot.
                    pattern = Some(pat.clone());
                }
                K::PatternAliasTail if !name.starts_with(['$', '&']) => {
                    aliases.push(identifier(&part)?)
                }
                K::PatternTypeAnnotation if pattern.as_ref() == Some(&pat) => (),
                K::PatternTypeAnnotation => {
                    ty = c.argument_shape(&one(&part, K::TypeExpression)?, 0)?
                }
                _ => return Err(unsupported(&part)),
            }
        }
        if id.kind() != K::ListPattern && pattern.as_ref() == Some(&pat) {
            // The whole pattern checks its annotation and aliases against
            // the same subject. Do not convert separately at the header.
            ty = None;
        }
        if params.len() > 64 || ((pattern.is_some() || !aliases.is_empty()) && !params.is_empty()) {
            return Err(unsupported(&header));
        }
        let body = rhs
            .first_child()
            .filter(|n| n.next_sibling().is_none())
            .ok_or_else(|| unsupported(&rhs))?;
        Ok(Self {
            name,
            params,
            body,
            ty,
            pattern,
            aliases,
        })
    }
}

pub(super) fn binding_name(node: &Node) -> Check<String> {
    if node.kind() == K::ParenthesizedPattern && !tokens(node).any(|t| t.kind() == K::Comma) {
        let pattern = one(node, K::Pattern)?;
        return binding_name(&one(&pattern, K::IdentifierPattern)?);
    }
    if let Some(n) = plain_identifier(node) {
        return Ok(n.into());
    }
    let mut ts = tokens(node);
    let sigil = ts
        .next()
        .filter(|t| {
            t.kind() == K::SigilIdentifier
                && (t.text().is_empty() || t.text().starts_with(['$', '&']))
        })
        .ok_or_else(|| unsupported(node))?;
    if ts.next().is_some() {
        return Err(unsupported(node));
    }
    Ok(crate::effect::nominal::syntax::surface::reference::sigil(sigil.text()).to_owned())
}

pub(super) fn visible(row: &Node) -> Check<Vec<String>> {
    let mut names = Vec::new();
    for effect in row.children() {
        if effect.kind() != K::TypeExpression {
            return Err(unsupported(&effect));
        }
        if effect
            .first_child()
            .is_some_and(|n| n.kind() == K::TypePathTail)
        {
            let (name, arity) = Catalog::row_name(&effect)?;
            if arity == 0
                && matches!(
                    name.as_str(),
                    "std::io::args"
                        | "std::time::clock"
                        | "std::io::file::file"
                        | "std::io::file::io_err"
                )
            {
                names.push(name);
                continue;
            }
            return Err(unsupported(&effect));
        }
        if effect.children().any(|n| n.kind() != K::TypeApplyArgument) {
            return Err(unsupported(&effect));
        }
        if let Some(name) = plain_identifier(&effect) {
            names.push(name.to_string());
        } else if !tokens(&effect)
            .next()
            .is_some_and(|t| t.kind() == K::SigilIdentifier)
        {
            return Err(unsupported(&effect));
        }
    }
    Ok(names)
}

#[derive(Default)]
pub(super) struct Pending {
    entries: FxHashMap<String, u32>,
    aliases: Vec<Alias>,
    flat: Vec<Option<Definition>>,
    bodies: Vec<(Option<usize>, u32, Definition)>,
}

// A reader can precede the initializer in code order. Remember both
// ends until even reads from deferred bodies have been resolved.
struct Alias {
    position: usize,
    slot: u32,
    pc: Option<usize>,
    entry: Option<u32>,
}

// Ordinary declarations can be forward references. A projected binding
// is initialized by its pattern; including it in the lexical count must
// not remove the first ordinary binding's already supported forward
// reference. Nor may a later ordinary binding preempt an earlier pattern.
struct NameUse {
    first: usize,
    count: u32,
    ordinary: u32,
}

impl NameUse {
    fn prebound(&self, at: usize) -> bool {
        self.first == at && self.ordinary == 1
    }
}

enum Item {
    Inactive,
    Pattern(Node, Node, Option<Shape>),
    Unopened(usize),
    State(u32, String, Node, Option<Shape>),
    Function(u32, Definition),
    Value(u32, Definition),
    Expr(Node),
}

impl<'a> Compiler<'a> {
    fn declared_function(&mut self, def: &Definition) -> u32 {
        let id = self.reserve(&def.params);
        if let Some(debug) = &mut self.debug {
            debug.function(id, &def.name);
        }
        if let Some(&mask) = self.facts.erased.get(&def.body) {
            self.p.functions[id as usize].erased = mask;
        }
        id
    }

    pub(super) fn open_global(&mut self, name: &str, index: usize, site: &Node) -> Check<Src> {
        let def = self.pending.flat[index]
            .take()
            .ok_or_else(|| unsupported(site))?;
        let id = self.declared_function(&def);
        self.pending.bodies.push((None, id, def));
        let src = Src::Function(id);
        let slot = self
            .names
            .get_mut(name)
            .and_then(|xs| xs.last_mut())
            .ok_or_else(|| unsupported(site))?;
        *slot = Binding::Bound {
            src,
            level: 0,
            access: Access::Value,
        };
        Ok(src)
    }

    // RegisterCalls.linked_entries. Close the table under actual reads,
    // including partial applications which never opened the target.
    // Reserve before emitting any body so a cycle reuses the same entry.
    pub(super) fn reserve_read(&mut self, link: &Link, key: &str, site: &Node) -> Check<Src> {
        let id = self.reserve_entry(link, key, site)?;
        self.dependency(id);
        Ok(self.specialize(Src::Function(id), site))
    }

    fn reserve_entry(&mut self, link: &Link, key: &str, site: &Node) -> Check<u32> {
        let id = if let Some(&id) = self.pending.entries.get(key) {
            id
        } else {
            let i = self
                .declarations
                .position(key)
                .ok_or_else(|| unsupported(site))?;
            let n = link
                .value_stream()
                .and_then(|items| items.get(i))
                .filter(|n| n.kind() == K::BindingStatement && modules::function(n))
                .ok_or_else(|| unsupported(site))?;
            let mut def = Definition::read(self, n)?;
            def.link(link, i, n)?;
            if def.name != key || def.params.is_empty() || self.facts.open.contains_key(&def.body) {
                return Err(unsupported(site));
            }
            let id = self.declared_function(&def);
            self.pending
                .entries
                .insert(std::mem::take(&mut def.name), id);
            self.pending.bodies.push((Some(i), id, def));
            id
        };
        Ok(id)
    }

    pub(super) fn read_alias(&mut self, i: usize, site: &Node) -> Check<Src> {
        if self.pending.aliases[i].entry.is_none() {
            let (link, _) = self.namespace.ok_or_else(|| unsupported(site))?;
            let key = link.at(self.pending.aliases[i].position).key();
            let id = self.reserve_entry(link, &key, site)?;
            self.pending.aliases[i].entry = Some(id);
        }
        Ok(Src::Global(self.pending.aliases[i].slot))
    }

    pub(super) fn module(&mut self, root: &Node, source: Source<'a>) -> Check<()> {
        let linked = source.linked;
        let partition = if let Some(link) = linked {
            if source.items.is_some() {
                return Err(unsupported(root));
            }
            Some(link.value_stream().ok_or_else(|| unsupported(root))?)
        } else {
            source.items
        };
        let mut items = Vec::new();
        let mut counts = FxHashMap::default();
        let mut fixed_names = source.flat;
        let mut allow_entry_aliases = linked.is_none()
            && (!self.facts.floor_calls.is_empty() || !self.facts.methods.is_empty());
        let declarations = partition.into_iter().flatten().cloned().chain(
            partition
                .is_none()
                .then(|| root.children())
                .into_iter()
                .flatten(),
        );
        for (i, n) in declarations.enumerate() {
            // Keep one item per checked position. Headers in other namespaces
            // need their own identities and must decline before execution.
            if linked.is_some()
                && !matches!(
                    n.kind(),
                    K::BindingStatement
                        | K::OperatorChain
                        | K::PostfixIfExpression
                        | K::StructDeclaration
                        | K::CastDeclaration
                )
            {
                return Err(unsupported(&n));
            }
            match n.kind() {
                K::ActDeclaration => self.declare(&n, false)?,
                K::EnumDeclaration => self.declare_enum(&n)?,
                K::ErrorDeclaration => self.declare_error(&n)?,
                K::StructDeclaration => {
                    if let Some(link) = linked {
                        let key = link.at(i).key();
                        let owner = link.structure(&key).ok_or_else(|| unsupported(&n))?;
                        let id = self.structure(&n, owner)?;
                        self.bind(&key, Src::Function(id));
                        items.push(Item::Inactive);
                    } else {
                        self.declare_struct(&n)?;
                    }
                }
                // The body is compiled with the other selected members.
                K::CastDeclaration if linked.is_some() => items.push(Item::Inactive),
                K::TypeDeclaration
                | K::RoleDeclaration
                | K::ImplDeclaration
                | K::CastDeclaration => (),
                K::BindingStatement => {
                    // RegisterCalls.linked_entries. The checker already
                    // classified this declaration as a function. Keep its
                    // position, but skip the entire header if no body was
                    // opened. A later read can reserve it by position.
                    if linked.is_some()
                        && modules::function(&n)
                        && let Some(body) = n.last_child().and_then(|rhs| rhs.first_child())
                        && !self.facts.open.contains_key(&body)
                    {
                        items.push(Item::Inactive);
                        continue;
                    }
                    let mut def = Definition::read(self, &n)?;
                    let position = items.len();
                    let mut note_name = |key: String, projected: bool| {
                        let entry = counts.entry(key).or_insert(NameUse {
                            first: position,
                            count: 0,
                            ordinary: 0,
                        });
                        entry.count += 1;
                        entry.ordinary += u32::from(!projected);
                    };
                    if let Some(link) = linked {
                        if let Some(debug) = &mut self.debug
                            && n.parent().as_ref() == Some(self.root)
                        {
                            debug
                                .spellings
                                .insert(link.at(i).binding_key(&def.name), def.name.clone());
                        }
                        def.link(link, i, &n)?;
                    }
                    if let Some(p) = def.pattern {
                        // All names, including projected binders and their
                        // aliases, participate in the same shadowing table.
                        // A later scalar declaration must not be prebound as
                        // unique when this pattern already introduces its name.
                        for name in binders::names(&p)? {
                            let key = match linked {
                                Some(link) => link.at(i).binding_key(&name),
                                None => name,
                            };
                            note_name(key, true);
                        }
                        // A product still has to be published in source order.
                        fixed_names = false;
                        allow_entry_aliases = false;
                        items.push(Item::Pattern(p, def.body, def.ty));
                        continue;
                    }
                    if let Some(key) = def.name.strip_prefix('$') {
                        if !def.params.is_empty() {
                            return Err(unsupported(&n));
                        }
                        let name = format!("&{key}");
                        note_name(name.clone(), false);
                        let slot = self.p.globals as u32;
                        self.p.globals += 1;
                        items.push(Item::State(slot, name, def.body, def.ty));
                        continue;
                    }
                    note_name(def.name.clone(), false);
                    for name in &def.aliases {
                        note_name(name.clone(), false);
                    }
                    if def.params.is_empty() {
                        let i = self.p.globals as u32;
                        self.p.globals += 1;
                        items.push(Item::Value(i, def));
                    } else if source.flat
                        && !self.facts.open.contains_key(&def.body)
                        && !self.facts.separate.contains(&def.body)
                    {
                        items.push(Item::Unopened(self.pending.flat.len()));
                        self.pending.flat.push(Some(def));
                    } else {
                        let id = self.declared_function(&def);
                        if !self.facts.methods.is_empty()
                            || !self.facts.targets.is_empty()
                            || !self.facts.floor_calls.is_empty()
                        {
                            self.dictionaries.definitions.insert(def.body.clone(), id);
                        }
                        items.push(Item::Function(id, def));
                    }
                }
                K::UseDeclaration
                    if self
                        .facts
                        .reference_imports
                        .as_ref()
                        .is_some_and(|s| s.contains(&n))
                        || self
                            .facts
                            .enum_imports
                            .get(&n)
                            .is_some_and(|family| self.variants.contains_key(family))
                        || control::standard(&n)
                        || library::standard_import(&n, self.catalog.is_some()) =>
                {
                    ()
                }
                K::OperatorChain | K::ForStatement | K::PostfixIfExpression => {
                    items.push(Item::Expr(n))
                }
                _ => return Err(unsupported(&n)),
            }
        }
        // Forward references to literal values need no runtime cell.
        let mut aliases = Vec::new();
        let fixed_names =
            fixed_names && !self.pending.flat.is_empty() && counts.values().all(|n| n.count == 1);
        for (i, item) in items.iter_mut().enumerate() {
            // RegisterCalls.linked_entries. Only a stable top-level scope
            // can be entered after every initializer has been lowered.
            if let Item::Unopened(index) = *item {
                let def = self.pending.flat[index]
                    .take()
                    .ok_or_else(|| unsupported(root))?;
                if fixed_names {
                    self.bind_name(&def.name, Binding::Unopened(index));
                    self.pending.flat[index] = Some(def);
                    continue;
                }
                *item = Item::Function(self.declared_function(&def), def);
            }
            match &*item {
                // Functions may precede the cell, but initialization
                // and publication still happen at the declaration.
                Item::State(slot, name, ..) if counts[name].prebound(i) => {
                    self.bind(name, Src::Global(*slot))
                }
                Item::Function(id, def) if counts[&def.name].prebound(i) => {
                    self.bind(&def.name, Src::Function(*id))
                }
                Item::Value(slot, def)
                    if def.name != "_"
                        && std::iter::once(&def.name)
                            .chain(&def.aliases)
                            .any(|name| name != "_" && counts[name].prebound(i)) =>
                {
                    let mut src = Src::Global(*slot);
                    if def.ty.is_none()
                        && def.body.kind() == K::OperatorChain
                        && !self.facts.casts.contains_key(&def.body)
                        && let Some(head) = def.body.first_child()
                        && head.next_sibling().is_none()
                    {
                        // RegisterCalls.entry_alias. A bare read of a closed
                        // function has no initializer effects. If another
                        // expression reads the alias, it reserves the original
                        // entry in the declaration's own namespace.
                        if let Some(link) = linked
                            && head.kind() == K::IdentifierExpression
                            && let Some(name) = plain_identifier(&head)
                            && !matches!(name, "true" | "false")
                            && let Some(key) = link.value_key(Some(i), name, &head, || false)?
                        {
                            if let Some(&binding @ Binding::LinkedAlias(_)) =
                                self.names.get(key).and_then(|xs| xs.last())
                            {
                                self.bind_name(&def.name, binding);
                                continue;
                            }
                            if let Some(position) =
                                self.declarations.unopened_alias(&def.name, key, self.facts)
                                && link.at(position).key() == key
                            {
                                let index = self.pending.aliases.len();
                                self.pending.aliases.push(Alias {
                                    position,
                                    slot: *slot,
                                    pc: None,
                                    entry: None,
                                });
                                self.bind_name(&def.name, Binding::LinkedAlias(index));
                                continue;
                            }
                        }
                        if allow_entry_aliases
                            && def.aliases.is_empty()
                            && head.kind() == K::IdentifierExpression
                        {
                            aliases.push((def.name.as_str(), head));
                        } else if let Some(value) = self.scalar(&head)? {
                            src = value;
                        }
                    }
                    // Each alias is a name for the same value, but its own
                    // first declaration governs the initial lexical lookup.
                    // Later declarations bind in source order.
                    for name in std::iter::once(&def.name).chain(&def.aliases) {
                        if counts[name].prebound(i) {
                            self.bind(name, src);
                        }
                    }
                }
                Item::Value(_, def) if def.name == "_" && !def.aliases.is_empty() => {
                    return Err(unsupported(&def.body));
                }
                _ => (),
            }
        }
        self.link_conditions(root, linked)?;
        self.member_bodies(root, &aliases, linked)?;
        let mut fixed = 0;
        for (i, item) in items.into_iter().enumerate() {
            self.namespace = linked.map(|link| (link, Some(i)));
            match item {
                Item::Inactive | Item::Unopened(_) => (),
                Item::State(slot, name, body, ty) => {
                    self.initializer(&body);
                    let x = self.expr(&body, 0)?;
                    let x = self.cast(x, ty);
                    self.emit(Instr::Open(fixed, x));
                    self.emit(Instr::Publish(slot, Src::Local(fixed + 1)));
                    if counts[&name].count > 1 {
                        self.bind(&name, Src::Global(slot));
                    }
                    fixed += 1;
                    self.top = fixed;
                }
                Item::Pattern(pattern, body, ty) => {
                    self.initializer(&body);
                    let x = self.expr(&body, 0)?;
                    // Like a local value binding, publish projections of
                    // the checked subject. A whole product annotation
                    // can change its representation before any field is read.
                    let x = self.cast(x, ty);
                    let old = self.bound.len();
                    self.bind_result(&pattern, x, fixed, 0)?;
                    let mut globals = Vec::new();
                    for name in self.bound[old..].to_owned() {
                        let x = self.read(&name, &pattern)?;
                        let slot = self.p.globals as u32;
                        self.p.globals += 1;
                        self.emit(Instr::Publish(slot, x));
                        let key = match linked {
                            Some(link) => link.at(i).binding_key(&name),
                            None => name,
                        };
                        globals.push((key, slot));
                    }
                    self.close(old);
                    for (name, slot) in globals {
                        self.bind(&name, Src::Global(slot));
                    }
                    self.top = fixed;
                }
                Item::Function(id, def) => {
                    if counts[&def.name].count > 1 {
                        self.bind(&def.name, Src::Function(id));
                    }
                    let f = self.function(id, &def.params, &def.body, None, def.ty, 0)?;
                    debug_assert_eq!(f, Src::Function(id));
                }
                Item::Value(slot, def) => {
                    // Literal globals can be read before their declaration (§2.1).
                    // Mark the declaration even when there is no Publish.
                    self.initializer(&def.body);
                    let names = || std::iter::once(&def.name).chain(&def.aliases);
                    let prebound =
                        names().find(|name| name.as_str() != "_" && counts[*name].prebound(i));
                    if let Some(prebound) = prebound
                        && let Some(&binding) = self.names.get(prebound).and_then(|xs| xs.last())
                        && !binding.global_slot()
                    {
                        if let Binding::LinkedAlias(i) = binding
                            && self.pending.aliases[i].slot == slot
                        {
                            let pc = self.emit(Instr::Jump(self.p.code.len() + 1));
                            self.pending.aliases[i].pc = Some(pc);
                        }
                        if !def.aliases.is_empty() {
                            // The first name may already denote a literal.
                            // The repeated names begin denoting that exact
                            // value here, without evaluating the RHS again.
                            let value = self.read(prebound, &def.body)?;
                            for name in names().filter(|name| counts[*name].count != 1) {
                                self.bind(name, value);
                            }
                        }
                        continue;
                    }
                    let src = self.expr(&def.body, 0)?;
                    let src = self.cast(src, def.ty);
                    self.emit(Instr::Publish(slot, src));
                    self.top = fixed;
                    for name in names().filter(|name| counts[*name].count != 1) {
                        self.bind(name, Src::Global(slot));
                    }
                }
                Item::Expr(n) => {
                    self.statement(&n);
                    self.expr(&n, 0)?;
                    self.top = fixed;
                }
            }
        }
        // Emit these bodies outside the referring lexical scopes.
        while let Some((position, id, def)) = self.pending.bodies.pop() {
            self.namespace = linked.map(|link| (link, position));
            let f = self.function(id, &def.params, &def.body, None, def.ty, 0)?;
            debug_assert_eq!(f, Src::Function(id));
        }
        // Preserve the exact publication and the ordinary global read
        // when the value is used. Unread pure aliases leave a fallthrough.
        for alias in &self.pending.aliases {
            if let Some(id) = alias.entry {
                let pc = alias.pc.ok_or_else(|| unsupported(root))?;
                self.p.code[pc] = Instr::Publish(alias.slot, Src::Function(id));
            }
        }
        self.namespace = None;
        Ok(())
    }

    // RegisterCalls.entry_alias. Resolve before any user body reads a
    // global. Preserve the closed entry and select its row at each read.
    pub(super) fn bind_entry_aliases(&mut self, aliases: &[(&str, Node)]) {
        if self.dictionaries.required.is_empty() {
            return;
        }
        for (alias, head) in aliases {
            if let Some(name) = plain_identifier(head)
                && !matches!(name, "true" | "false")
                && let Some(&Binding::Bound {
                    src: Src::Function(id),
                    ..
                }) = self.names.get(name).and_then(|xs| xs.last())
                && self.dictionaries.required.contains(&id)
                && let Some(Binding::Bound { src, .. }) =
                    self.names.get_mut(*alias).and_then(|xs| xs.last_mut())
            {
                *src = Src::Function(id);
            }
        }
    }

    pub(super) fn permission(&mut self, names: &[String]) -> usize {
        let permission = match names {
            [] => Permission::Hidden,
            [glob] if glob == "_" => Permission::Glob,
            names => {
                let mut ids = names.iter().map(|n| self.parent(n)).collect::<Vec<_>>();
                ids.sort_unstable();
                ids.dedup();
                Permission::Only(ids)
            }
        };
        self.p.permissions.push(permission);
        self.p.permissions.len() - 1
    }

    pub(super) fn reserve(&mut self, params: &[Param]) -> u32 {
        let id = self.p.functions.len() as u32;
        // A pattern may have effectful defaults. Complete that stage
        // as soon as the matching argument is supplied, even partially.
        let boundary = params
            .iter()
            .position(Param::finishes_stage)
            .map_or(params.len(), |i| i + 1);
        let (params, rest) = params.split_at(boundary);
        let grants = self.p.permissions.len();
        let mut records = 0;
        let mut delayed = 0;
        for (i, param) in params.iter().enumerate() {
            let index = self.permission(&param.visible);
            if !param.payloads.is_empty() {
                self.p.tag_permissions.insert(index, param.payloads.clone());
            }
            if param
                .pattern
                .as_ref()
                .is_some_and(|n| n.kind() == K::RecordPattern)
            {
                records |= 1u64 << i;
            }
            if param.delayed {
                delayed |= 1u64 << i;
            }
        }
        let lists = params
            .iter()
            .enumerate()
            .filter_map(|(i, param)| {
                let shape = param.ty.as_ref()?;
                (!param.delayed && matches!(shape, Shape::List(_))).then(|| (i, shape.clone()))
            })
            .collect();
        self.edges.push(Vec::new());
        self.p.functions.push(Function {
            pc: 0,
            arity: params.len(),
            lexical: 0,
            delayed,
            records,
            grants,
            charged: false,
            strict: None,
            numeric: false,
            real: Default::default(),
            rebuild: Default::default(),
            helper: Default::default(),
            depth: Depth::Closed,
            group: 0,
            erased: 0,
            single_force: false,
            entry: Entry::Code,
            next: None,
            lists,
        });
        if !rest.is_empty() {
            let next = self.reserve(rest);
            self.p.functions[id as usize].next = Some(next);
        }
        id
    }

    pub(super) fn function(
        &mut self,
        id: u32,
        params: &[Param],
        body: &Node,
        local_name: Option<&str>,
        ty: Option<Shape>,
        d: usize,
    ) -> Check<Src> {
        let f = &mut self.p.functions[id as usize];
        if params.is_empty() && self.facts.replies.contains(body) {
            f.depth = Depth::Reply;
        } else if self.facts.jumps.contains(body) {
            f.depth = Depth::Shared;
        } else if self.facts.separate.contains(body) {
            f.depth = Depth::Separate;
        } else if let Some(&open) = self.facts.open.get(body) {
            f.depth = Depth::Open(open);
        }
        if let Some(next) = f.next {
            let (head, rest) = params.split_at(f.arity);
            self.function_code(id, head, local_name, None, d, |c| {
                c.function(next, rest, body, None, ty, d + 1)
            })
        } else {
            self.function_code(id, params, local_name, ty, d, |c| {
                c.numbers(body)?;
                if c.debug.is_some() && body.kind() != K::IndentedStatementBlock {
                    c.statement(body);
                }
                c.lifted_body(body, d + 1)
            })
        }
    }

    pub(super) fn defer(
        &mut self,
        d: usize,
        body: impl FnOnce(&mut Self) -> Check<Src>,
    ) -> Check<Src> {
        let id = self.reserve(&[]);
        self.function_code(id, &[], None, None, d, body)
    }

    pub(super) fn function_code(
        &mut self,
        id: u32,
        params: &[Param],
        local_name: Option<&str>,
        ty: Option<Shape>,
        d: usize,
        body: impl FnOnce(&mut Self) -> Check<Src>,
    ) -> Check<Src> {
        let skip = self.emit(Instr::Jump(0));
        self.p.functions[id as usize].pc = self.p.code.len();
        let old = self.bound.len();
        let dest = self.top;
        self.top = 1 + params.len() as u32;
        self.dependency(id);
        let prefix = self.scopes.last_mut().unwrap().siblings.take();
        let sibling = prefix.is_some();
        self.scopes.push(Scope {
            up: prefix.unwrap_or_default(),
            function: Some(id as usize),
            ..Scope::default()
        });
        if let Some(name) = local_name {
            if let Some(debug) = &mut self.debug {
                debug.function(id, name);
            }
            self.bind(name, Src::Local(0));
        }
        for (i, param) in params.iter().enumerate() {
            let arg = i as u32 + 1;
            if param.delayed {
                if let Some(pattern) = &param.pattern {
                    return Err(unsupported(pattern));
                }
                // The row annotates evaluation of the argument. Convert
                // its result once per force, including after a resume.
                let view = param.ty.clone().map(|shape| self.conversion(shape));
                self.bind_with(&param.name, Src::Local(arg), Access::Force(view));
                continue;
            }
            // ConvertedArgument.move: only the converted slot is bound
            // or destructured. Keeping the raw list argument in this
            // frame would make a uniquely owned accumulator look shared.
            // A tuple parameter without an outer alias is read exactly
            // once, by Unpack. Do not retain this hidden copy of all
            // fields across the body of a fold.
            let unpack = param.ty.is_none()
                && param.pattern.as_ref().is_some_and(|p| {
                    p.kind() == K::ParenthesizedPattern
                        && crate::effect::nominal::syntax::script::product::comma(p)
                });
            let input =
                if self.debug.is_none() && (unpack || matches!(param.ty, Some(Shape::List(_)))) {
                    Src::Take(arg)
                } else {
                    Src::Local(arg)
                };
            let slot = self.cast(input, param.ty.clone());
            if let Some(pattern) = &param.pattern {
                self.destructure(pattern, slot, d + 1)?;
            } else {
                self.bind(&param.name, slot);
            }
        }
        let answer = body(self)?;
        let answer = self.cast(answer, ty);
        self.emit(Instr::Return(answer));
        self.patch(skip);
        self.close(old);
        let scope = self.scopes.pop().unwrap();
        if let Some(debug) = &mut self.debug
            && !scope.up.is_empty()
        {
            let parent = self.scopes.last().unwrap().function;
            debug
                .environments
                .insert(id as usize, (parent, scope.up.clone()));
        }
        self.p.functions[id as usize].single_force = scope.forces == 1;
        self.p.functions[id as usize].lexical = scope.up.len();
        self.top = dest;
        // Even a nested function with no free value slots may share
        // its enclosing parameters' protections with another closure.
        // The machine elides the environment if both parts are empty.
        Ok(if sibling {
            self.scopes.last_mut().unwrap().siblings = Some(scope.up);
            Src::Function(id)
        } else if scope.up.is_empty() && (self.scopes.len() == 1 || params.is_empty()) {
            Src::Function(id)
        } else {
            let up = self.args(&scope.up);
            self.produce(dest, Instr::Closure(dest, id, up))
        })
    }

    pub(super) fn thunk(&mut self, expr: &Node, d: usize) -> Check<Src> {
        let id = self.reserve(&[]);
        self.function(id, &[], expr, None, None, d)
    }

    pub(super) fn lambda(&mut self, node: &Node, d: usize) -> Check<Src> {
        self.lambda_from(node, 0, d)
    }

    pub(super) fn lambda_from(&mut self, node: &Node, supplied: usize, d: usize) -> Check<Src> {
        let mut params = Vec::new();
        for param in lambda::parameters(node).skip(supplied) {
            params.push(match param {
                lambda::Parameter::Name(token) => Param::name(token.text()),
                lambda::Parameter::Pattern(n) => Param::read(self, n)?,
            });
        }
        if params.is_empty() || params.len() > 64 {
            return Err(unsupported(node));
        }
        let body = node.last_child().ok_or_else(|| unsupported(node))?;
        let id = self.reserve(&params);
        // A lambda on a recursive path does not by itself introduce
        // another recursive definition. A checked invocation or a
        // closed scalar caller can still charge this entry explicitly.
        self.p.functions[id as usize].depth = Depth::Open(Default::default());
        self.function(id, &params, &body, None, None, d)
    }

    pub(super) fn block(&mut self, node: &Node, d: usize) -> Check<Src> {
        self.statements(
            &mut acts::statements(node).skip_while(|n| n.kind() == K::WhereClause),
            d,
        )
    }

    // RegisterCalls.linked_entries. The local binding still shadows any
    // outer one. A read in retained code invalidates the prediction.
    fn unused_local(&self, def: &Definition) -> bool {
        self.facts.local_reads_open
            && !self.facts.open.contains_key(&def.body)
            && !self.facts.separate.contains(&def.body)
    }

    // The checker has already partitioned the contiguous declarations.
    // Reuse its order so forward references and rebinding agree.
    fn local_group(
        &mut self,
        first: &Node,
        remaining: &mut dyn Iterator<Item = Node>,
        components: &[crate::recursive::graph::Group],
        visited: bool,
        d: usize,
    ) -> Check<()> {
        let n = components.iter().map(|xs| xs.len()).sum();
        let mut defs = Vec::with_capacity(n);
        defs.push(Definition::read(self, first)?);
        while defs.len() < n {
            let next = remaining.next().ok_or_else(|| unsupported(first))?;
            defs.push(Definition::read(self, &one(&next, K::BindingStatement)?)?);
        }
        for group in components {
            if visited && group.iter().all(|&i| self.unused_local(&defs[i])) {
                for &i in group {
                    self.bind_name(&defs[i].name, Binding::UnusedLocal);
                }
                continue;
            }
            if let &[i] = group.as_slice() {
                let f = &defs[i];
                let id = self.reserve(&f.params);
                let x = self.function(id, &f.params, &f.body, Some(&f.name), f.ty.clone(), d)?;
                self.bind_function(&f.name, x, id);
                continue;
            }
            let old = self.bound.len();
            let mut members = Vec::with_capacity(group.len());
            for &i in group {
                let f = &defs[i];
                let id = self.reserve(&f.params);
                // The name denotes a member of the next activation.
                // Deeper lambdas capture it from that activation.
                self.bind_at(&f.name, Src::Peer(id), Access::Value, self.scopes.len());
                members.push((f, id));
            }
            self.scopes.last_mut().unwrap().siblings = Some(Vec::new());
            for &(f, id) in &members {
                self.function(id, &f.params, &f.body, Some(&f.name), f.ty.clone(), d)?;
            }
            self.close(old);
            let captures = self.scopes.last_mut().unwrap().siblings.take().unwrap();
            let start = self.top;
            for (f, id) in members {
                // All peers share the final environment of the group.
                self.p.functions[id as usize].lexical = captures.len();
                let dst = self.top;
                let x = if captures.is_empty() && self.scopes.len() == 1 {
                    Src::Function(id)
                } else if dst == start {
                    let up = self.args(&captures);
                    self.produce(dst, Instr::Closure(dst, id, up))
                } else {
                    self.produce(dst, Instr::Sibling(dst, Src::Local(start), id))
                };
                self.bind_function(&f.name, x, id);
            }
        }
        Ok(())
    }

    fn statements(&mut self, remaining: &mut dyn Iterator<Item = Node>, d: usize) -> Check<Src> {
        use crate::effect::nominal::syntax::script::bindings::LocalStep;
        let old = self.bound.len();
        let dest = self.top;
        let mut value = Src::Unit;
        let enclosing = self.scopes.last().unwrap().point;
        let mut opened = 0;
        let mut fixed = self.top;
        while let Some(statement) = remaining.next() {
            self.top = fixed;
            // A function read as a value may have no checked visits. In
            // its body an absent read says nothing about local liveness.
            let (step, visited) = match self.facts.statements.get(&statement) {
                Some(step) => (step.clone(), true),
                None => (LocalStep::read(&statement)?, false),
            };
            if !matches!(step, LocalStep::Functions(_)) {
                self.statement(&statement);
            }
            let item = match step {
                LocalStep::Continue(pattern, rhs, marker) => {
                    if d >= 96 {
                        return Err(unsupported(&statement));
                    }
                    let mut param = Param::name("_");
                    param.pattern = Some(pattern);
                    let params = [param];
                    let id = self.reserve(&params);
                    let src = self.function_code(id, &params, None, None, d, |c| {
                        c.statements(remaining, d + 1)
                    })?;
                    let binding = Binding::Bound {
                        src,
                        level: self.scopes.len() - 1,
                        access: Access::Value,
                    };
                    let outer = self.marker.replace((marker, binding));
                    value = self.expr(&rhs, d + 1)?;
                    self.marker = outer;
                    break;
                }
                LocalStep::Functions(item) if self.facts.groups.contains_key(&item) => {
                    self.local_group(&item, remaining, &self.facts.groups[&item], visited, d + 1)?;
                    fixed = self.top;
                    value = Src::Unit;
                    continue;
                }
                LocalStep::Value(item, ..) | LocalStep::Functions(item) | LocalStep::Expr(item) => {
                    item
                }
            };
            if item.kind() == K::BindingStatement {
                let def = Definition::read(self, &item)?;
                if visited && !def.params.is_empty() && self.unused_local(&def) {
                    self.bind_name(&def.name, Binding::UnusedLocal);
                    value = Src::Unit;
                    continue;
                }
                let mut entry = None;
                let src = if def.params.is_empty() {
                    let x = self.expr(&def.body, d + 1)?;
                    self.cast(x, def.ty)
                } else {
                    let id = self.reserve(&def.params);
                    entry = Some(id);
                    self.function(id, &def.params, &def.body, Some(&def.name), def.ty, d + 1)?
                };
                if let Some(key) = def.name.strip_prefix('$') {
                    if !def.params.is_empty() {
                        return Err(unsupported(&item));
                    }
                    self.emit(Instr::Open(fixed, src));
                    self.bind(&format!("&{key}"), Src::Local(fixed + 1));
                    self.top = fixed + 2;
                    opened += 1;
                } else if let Some(p) = def.pattern {
                    self.bind_result(&p, src, fixed, d + 1)?;
                } else {
                    if let Some(id) = entry {
                        self.bind_function(&def.name, src, id);
                    } else {
                        self.bind(&def.name, src);
                    }
                    for name in def.aliases {
                        self.bind(&name, src)
                    }
                }
                fixed = self.top;
                value = Src::Unit;
            } else {
                value = self.expr(&item, d + 1)?;
            }
        }
        self.close(old);
        self.scopes.last_mut().unwrap().point = enclosing;
        if opened > 0 {
            self.emit(Instr::Close(opened));
        }
        Ok(self.place(dest, value))
    }
}
