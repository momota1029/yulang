//! §4.4 and §6.4. Use the declaration selected at a source occurrence.
//! A method entry takes the receiver first. A keyed projection still
//! takes a second, strict argument even when the body never uses it.
use super::super::super::Selection;
use super::*;
use crate::effect::nominal::syntax::script::attached::DebugPlan;
use bindings::{Definition, Param};
use rustc_hash::FxHashSet;
use smallvec::SmallVec;

struct Constructor {
    layout: usize,
    casts: Vec<Option<Shape>>,
    entry: Option<u32>,
    positions: Option<FxHashMap<Arc<str>, usize>>,
}

#[derive(Default)]
pub(super) struct Members {
    named: FxHashMap<u32, Constructor>,
    requested: Vec<(u32, Vec<Param>)>,
    pub(super) entries: FxHashMap<Node, u32>,
    pub(super) empty: FxHashMap<u32, usize>,
    arithmetic: FxHashMap<crate::effect::nominal::syntax::script::Arithmetic, u32>,
    keys: FxHashMap<String, u32>,
    list_index: Option<u32>,
    applied: FxHashSet<Node>,
    displayed: FxHashSet<Node>,
}

impl Members {
    pub(super) fn validate(&self, root: &Node, facts: &Facts) -> Check<()> {
        // Never emit a structural rendering if the source checker
        // chose an explicit method, even through a higher-order caller.
        for (site, s) in &facts.displays {
            if !matches!(s, Selection::Other) && !self.displayed.contains(site) {
                return Err(unsupported(site));
            }
        }
        for (site, body) in &facts.casts {
            if body.is_none()
                || !self.applied.contains(site) && site.ancestors().last().as_ref() == Some(root)
            {
                return Err(unsupported(site));
            }
        }
        Ok(())
    }
}

impl<'a> Compiler<'a> {
    pub(super) fn declare_struct(&mut self, n: &Node) -> Check<()> {
        let name = identifier(n)?;
        let id = self.structure(n, &name)?;
        self.bind(&name, Src::Function(id));
        Ok(())
    }

    pub(super) fn layout(&mut self, n: &Node, name: &str) -> Check<Arc<Structure>> {
        let facts = self.facts;
        let shape = facts.shapes.get(name).ok_or_else(|| unsupported(n))?;
        let layout = facts.layouts.get(name).ok_or_else(|| unsupported(n))?;
        let mut structure = Structure {
            name: name.into(),
            keys: shape
                .ordered
                .iter()
                .map(|(key, _)| Arc::from(key.as_str()))
                .collect(),
            positional: shape.positional,
            grants: shape
                .ordered
                .iter()
                .map(|(_, ty)| self.field_grant(ty.as_ref()))
                .collect::<Check<_>>()?,
            debug_via: None,
            equality: None,
            comparison: None,
            traversal: None,
        };
        let index = |key: &String| structure.field(key).map_err(|_| unsupported(n));
        let equality = layout
            .equality_fields()
            .map(|keys| keys.iter().map(index).collect::<Check<Vec<_>>>())
            .transpose()?;
        let traversal = facts
            .traversals
            .get(name)
            .map(|keys| keys.iter().map(index).collect::<Check<Vec<_>>>())
            .transpose()?;
        if let Some(DebugPlan::Via(key)) = &layout.debug {
            structure.debug_via = Some(index(key)?);
        }
        structure.equality = equality;
        structure.traversal = traversal;
        Ok(Arc::new(structure))
    }
    pub(super) fn product_layout(&mut self, layout: Arc<Structure>) -> usize {
        let index = self.p.layouts.len();
        self.p.layouts.push(layout);
        index
    }

    pub(super) fn structure(&mut self, n: &Node, name: &str) -> Check<u32> {
        let facts = self.facts;
        let shape = facts.shapes.get(name).ok_or_else(|| unsupported(n))?;
        let layout = self.layout(n, name)?;
        let structure = self.product_layout(layout);
        let arity = if shape.positional {
            shape.ordered.len()
        } else {
            1
        };
        if arity == 0 || arity > 64 {
            return Err(unsupported(n));
        }
        let params = (0..arity).map(|_| Param::transparent()).collect::<Vec<_>>();
        let id = self.reserve(&params);
        // A single named field can also parse as a colon application.
        // The constructor's domain, like a record pattern, disambiguates.
        if !shape.positional {
            if shape.ordered.is_empty() {
                self.members.empty.insert(id, structure);
            }
            self.p.functions[id as usize].records = 1;
        }
        let mut direct =
            (!shape.positional && self.debug.is_none() && (1..=64).contains(&shape.ordered.len()))
                .then(|| Constructor {
                    layout: structure,
                    casts: Vec::with_capacity(shape.ordered.len()),
                    entry: None,
                    positions: None,
                });
        self.function_code(id, &params, None, None, 0, |c| {
            let dst = c.top;
            let mut items = Vec::new();

            for (i, (key, ty)) in shape.ordered.iter().enumerate() {
                let tag = ty
                    .as_ref()
                    .map(|ty| c.argument_shape(ty, 0))
                    .transpose()?
                    .flatten();
                if let Some(plan) = &mut direct {
                    plan.casts.push(tag.clone());
                }
                if shape.positional {
                    items.push(c.cast(Src::Local(i as u32 + 1), tag));
                } else {
                    c.fields.insert(key.clone());
                    let value =
                        c.project(c.top, Src::Local(1), Projection::Named(key.as_str().into()));
                    let value = c.cast(value, tag);
                    items.push(value);
                }
            }
            let args = c.args(&items);
            Ok(c.build(dst, Product::Struct(structure, args)))
        })?;
        if let Some(plan) = direct {
            self.members.named.insert(id, plan);
        }
        Ok(id)
    }

    // record_fields has already emitted every expression in source
    // order. Gather only the references, in the same declaration order
    // used by the ordinary constructor's projections and conversions.
    pub(super) fn constructor_fields(
        &mut self,
        id: u32,
        fields: &[(Option<Arc<str>>, Src)],
    ) -> Option<(u32, SmallVec<[Src; 4]>)> {
        let plan = self.members.named.get_mut(&id)?;
        let keys = &self.p.layouts[plan.layout].keys;
        if fields.len() != keys.len() {
            return None;
        }
        let mut values = SmallVec::from_elem(Src::Unit, fields.len());
        let mut seen = 0u64;
        let mut permuted = false;
        for (i, (name, src)) in fields.iter().enumerate() {
            let name = name.as_ref()?;
            let position = if name == &keys[i] {
                i
            } else {
                permuted = true;
                // Only build the reverse index for a permuted call.
                let positions = plan.positions.get_or_insert_with(|| {
                    keys.iter()
                        .cloned()
                        .enumerate()
                        .map(|(i, k)| (k, i))
                        .collect()
                });
                *positions.get(name)?
            };
            // Named entries have at most 64 fields. Repeats, spreads
            // and unknown keys retain the original record operation.
            let bit = 1u64 << position;
            if seen & bit != 0 {
                return None;
            }
            seen |= bit;
            values[position] = *src;
        }
        if permuted && fields.iter().any(|(_, src)| matches!(src, Src::Take(_))) {
            return None;
        }
        let entry = if let Some(entry) = plan.entry {
            entry
        } else {
            let params = (0..keys.len())
                .map(|_| Param::transparent())
                .collect::<Vec<_>>();
            let entry = self.reserve(&params);
            self.members.named.get_mut(&id)?.entry = Some(entry);
            self.members.requested.push((id, params));
            entry
        };
        self.dependency(entry);
        Some((entry, values))
    }

    // Emit only the requested entries, outside the caller's lexical
    // scope. Keep the call boundary and the constructor's transparent
    // permissions even for fields that require no conversion.
    pub(super) fn constructor_bodies(&mut self) -> Check<()> {
        for (id, params) in std::mem::take(&mut self.members.requested) {
            let plan = self
                .members
                .named
                .remove(&id)
                .expect("reserved constructor");
            let entry = plan.entry.expect("field entry");
            if plan.casts.iter().all(Option::is_none) {
                self.p.functions[entry as usize].entry = Entry::Structure(plan.layout);
            }
            self.function_code(entry, &params, None, None, 0, |c| {
                let dst = c.top;
                let items = plan
                    .casts
                    .into_iter()
                    .enumerate()
                    .map(|(i, tag)| c.cast(Src::Local(i as u32 + 1), tag))
                    .collect::<Vec<_>>();
                let args = c.args(&items);
                Ok(c.build(dst, Product::Struct(plan.layout, args)))
            })?;
        }
        Ok(())
    }

    // A role fixes both ends of a callback independently of the
    // implementation's source annotations. The grant belongs to the
    // parameter receiving it, including when the method is partial.
    fn method_view(&mut self, def: &mut Definition) -> Check<()> {
        use crate::effect::nominal::syntax::script::{
            effects::ArgumentShape,
            rows::{Bound, Payload},
        };
        fn endpoint(payload: Payload) -> Option<Shape> {
            [Base::Rat, Base::Float]
                .into_iter()
                .find_map(|b| match payload {
                    Payload::Scalar(t) if t == Bound::scalar(b) => Some(Shape::Number(b)),
                    Payload::List(t) if t == Bound::scalar(b) => {
                        Some(Shape::List(Arc::new(Shape::Number(b))))
                    }
                    _ => None,
                })
        }
        let Some(sig) = self.facts.signatures.get(&def.body) else {
            return Ok(());
        };
        if let Some(b) = sig.output {
            def.ty = Some(Shape::Number(b));
            if sig.pair {
                for p in def.params.iter_mut().skip(1) {
                    p.ty = def.ty.clone();
                }
            }
        }
        if let Some(input) = &sig.ordinary {
            let param = def
                .params
                .get_mut(1)
                .ok_or_else(|| unsupported(&def.body))?;
            if let Some(grant) = input.grant() {
                param.visible = grant.names.clone();
            }
            param.ty = match input.shape() {
                ArgumentShape::Value(p) => endpoint(p),
                ArgumentShape::Function(x, y, _) => self.callback_view(endpoint(x), endpoint(y))?,
            };
        }
        Ok(())
    }

    pub(super) fn member_bodies(
        &mut self,
        root: &Node,
        aliases: &[(&str, Node)],
        linked: Option<&'a Link>,
    ) -> Check<()> {
        let facts = self.facts;
        let mut keys = Vec::new();
        let mut bodies = Vec::new();
        for (site, s) in &facts.selections {
            match s {
                Selection::Key(key)
                    if site.ancestors().last().as_ref() == Some(root)
                        || linked.is_some_and(|l| l.in_bundled_program(site)) =>
                {
                    keys.push(key.as_str())
                }
                Selection::Method(body) => bodies.push(body),
                _ => (),
            }
        }
        bodies.extend(facts.displays.values().filter_map(|s| match s {
            Selection::Method(body) => Some(body),
            _ => None,
        }));
        bodies.extend(facts.casts.values().flatten().flatten());
        bodies.extend(
            facts
                .methods
                .values()
                .flat_map(|m| m.calls.values())
                .filter_map(|s| match s {
                    Selection::Method(body) => Some(body),
                    _ => None,
                }),
        );
        // Derived bodies are checked syntax trees with their own root.
        // Their individual comparisons can select more Eq members.
        let operators = facts
            .operators
            .values()
            .filter_map(|s| match s {
                Selection::Method(body) => Some(body),
                _ => None,
            })
            .chain(facts.equal_tags.values())
            .chain(facts.equal_elements.values())
            .collect::<FxHashSet<_>>();
        bodies.extend(operators.iter().copied());
        bodies.sort_by_key(|n| n.text_range().start());
        keys.sort_unstable();
        keys.dedup();
        for key in keys {
            let params = [Param::name("_"), Param::name("_")];
            let id = self.reserve(&params);
            self.members.keys.insert(key.to_string(), id);
            self.function_code(id, &params, None, None, 0, |c| {
                Ok(c.project(c.top, Src::Local(1), Projection::Named(key.into())))
            })?;
        }
        let mut pending = Vec::new();
        for body in bodies {
            if self.members.entries.contains_key(body) {
                continue;
            }
            // A companion inherits a declaration position. A role default
            // or impl uses the header scope retained by the linker.
            let namespace = linked.and_then(|l| {
                let position = facts.companions.get(body).copied();
                l.path_scope(position, body).map(|_| (l, position))
            });
            if namespace.is_none()
                && !operators.contains(body)
                && body.ancestors().last().as_ref() != Some(root)
            {
                continue;
            }
            let item = body
                .parent()
                .and_then(|n| n.parent())
                .ok_or_else(|| unsupported(body))?;
            let (params, ty) = match item.kind() {
                K::BindingStatement => {
                    let mut def = Definition::header(self, &item, true)?;
                    self.method_view(&mut def)?;
                    if &def.body != body {
                        return Err(unsupported(body));
                    }
                    (def.params, def.ty)
                }
                K::CastDeclaration => {
                    let pat = item
                        .first_child()
                        .filter(|c| c.kind() == K::CastPattern)
                        .ok_or_else(|| unsupported(&item))?;
                    (vec![Param::read(self, one(&pat, K::Pattern)?)?], None)
                }
                _ => return Err(unsupported(body)),
            };
            let id = self.reserve(&params);
            self.members.entries.insert(body.clone(), id);
            pending.push((id, params, body, ty, namespace));
        }
        for (key, body) in &facts.equal_tags {
            let Some(&tag) = self.labels.get(key) else {
                continue;
            };
            let shape = facts.shapes.get(key).ok_or_else(|| unsupported(body))?;
            let fields = shape
                .ordered
                .iter()
                .map(|(name, _)| {
                    self.fields.insert(name.clone());
                    Arc::from(name.as_str())
                })
                .collect();
            let function = self.members.entries[body];
            let info =
                Arc::get_mut(&mut self.p.tags[tag as usize]).ok_or_else(|| unsupported(body))?;
            info.comparison = Some(Box::new(TagComparison { function, fields }));
        }
        self.bind_dictionaries()?;
        self.bind_entry_aliases(aliases);
        for (id, params, body, ty, namespace) in pending {
            self.namespace = namespace;
            self.function(id, &params, body, None, ty, 0)?;
        }
        self.namespace = None;
        Ok(())
    }

    pub(super) fn display_value(&mut self, site: &Node, dst: u32, x: Src) -> Check<Src> {
        let body = match self.facts.displays.get(site) {
            None | Some(Selection::Other) => return Ok(x),
            Some(Selection::Method(body)) => body,
            _ => return Err(unsupported(site)),
        };
        let id = self
            .members
            .entries
            .get(body)
            .copied()
            .filter(|id| !self.dictionaries.required.contains(id))
            .ok_or_else(|| unsupported(site))?;
        self.members.displayed.insert(site.clone());
        self.dependency(id);
        Ok(self.call(dst, Src::Function(id), &[x]))
    }

    pub(super) fn convert(&mut self, site: &Node, dst: u32, x: Src) -> Check<Src> {
        let Some(body) = self.facts.casts.get(site) else {
            return Ok(x);
        };
        let mut value = x;
        for step in body.as_deref().ok_or_else(|| unsupported(site))? {
            let id = *self
                .members
                .entries
                .get(step)
                .ok_or_else(|| unsupported(site))?;
            self.dependency(id);
            value = self.call(dst, Src::Function(id), &[value]);
        }
        self.members.applied.insert(site.clone());
        Ok(value)
    }

    pub(super) fn operator(&self, site: &Node, pos: u32) -> Check<Option<u32>> {
        match self.facts.operators.get(&(site.clone(), pos)) {
            Some(Selection::Method(body)) => self
                .members
                .entries
                .get(body)
                .copied()
                .map(Some)
                .ok_or_else(|| unsupported(site)),
            None | Some(Selection::Other) => Ok(None),
            _ => Err(unsupported(site)),
        }
    }

    pub(super) fn list_index_entry(&mut self, d: usize) -> Check<u32> {
        if let Some(entry) = self.members.list_index {
            return Ok(entry);
        }
        let params = [Param::transparent(), Param::transparent()];
        let entry = self.reserve(&params);
        self.function_code(entry, &params, None, None, d, |c| {
            let dst = c.top;
            Ok(c.produce(dst, Instr::Index(dst, Src::Local(1), Src::Local(2))))
        })?;
        self.members.list_index = Some(entry);
        Ok(entry)
    }

    pub(super) fn selected(
        &mut self,
        dst: u32,
        x: Src,
        site: &Node,
        args: &[Node],
        d: usize,
    ) -> Check<Option<(Src, usize)>> {
        let mut x = x;
        let id = match self.facts.selections.get(site) {
            Some(Selection::Mixed | Selection::Method(_)) if self.dictionaries.contains(site) => {
                let method = self.dictionary_entry(site, None)?;
                let count = expr::application_length(args);
                let value = self.apply_with(dst, method, Some(x), &args[..count], d)?;
                self.mark_edge(site);
                return Ok(Some((value, count)));
            }
            Some(Selection::Mixed | Selection::Effect(_)) => return Err(unsupported(site)),
            Some(Selection::ListIndex) => self.list_index_entry(d)?,
            Some(Selection::ReadReference) => {
                if args
                    .first()
                    .is_some_and(|n| n.kind() == K::CallTail && acts::empty_call(n).is_ok())
                {
                    return Ok(Some((self.reference_read(dst, x, site)?, 1)));
                }
                self.reference_get()?
            }
            Some(Selection::RunReference) => self.reference_run()?,
            Some(Selection::Arithmetic(op)) => {
                let operation = expr::arithmetic(op.infix()).ok_or_else(|| unsupported(site))?;
                x = self.operand_width(x, site, site.text_range().start().into(), operation)?;
                if let Some(id) = self.operator(site, site.text_range().start().into())? {
                    id
                } else if let Some(&entry) = self.members.arithmetic.get(op) {
                    entry
                } else {
                    let params = [Param::transparent(), Param::transparent()];
                    let entry = self.reserve(&params);
                    self.function_code(entry, &params, None, None, d, |c| {
                        let dst = c.top;
                        Ok(c.produce(
                            dst,
                            Instr::Binary(dst, operation, Src::Local(1), Src::Local(2)),
                        ))
                    })?;
                    self.members.arithmetic.insert(*op, entry);
                    entry
                }
            }
            Some(Selection::Default(key))
                if !args.is_empty() && key == "std::data::list::map_fold" =>
            {
                return Ok(None);
            }
            Some(Selection::Default(key)) => {
                let target = key.strip_prefix("std::control::nondet::").unwrap_or(key);
                let f = self
                    .library_function(target, site)?
                    .ok_or_else(|| unsupported(site))?;
                return Ok(Some((self.call(dst, f, &[x]), 0)));
            }
            Some(Selection::Field) => {
                let projection = Projection::Named(identifier(site)?.into());
                return Ok(Some((self.project(dst, x, projection), 0)));
            }
            Some(Selection::Key(key)) => *self
                .members
                .keys
                .get(key)
                .ok_or_else(|| unsupported(site))?,
            Some(Selection::Method(body)) => {
                if !args.is_empty()
                    && identifier(site).ok().as_deref() == Some("map")
                    && body.ancestors().last().as_ref()
                        == self.bundled.loaded.get("std::data::list")
                {
                    return Ok(None);
                } else if let Some(&id) = self.members.entries.get(body) {
                    id
                } else if let Some(id) = self.bundled_method(body)? {
                    self.members.entries.insert(body.clone(), id);
                    id
                } else {
                    return Ok(None);
                }
            }
            _ => return Ok(None),
        };
        if self.dictionaries.required.contains(&id) {
            return Err(unsupported(site));
        }
        self.dependency(id);
        let count = expr::application_length(args);
        let value = self.apply_with(dst, Src::Function(id), Some(x), &args[..count], d)?;
        self.mark_edge(site);
        Ok(Some((value, count)))
    }
}
