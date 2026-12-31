//! §§4.2, 4.7. A fresh opening of the public arrow owns a fresh set
//! of constructor variables. Match the solved value ports, never the
//! syntactic shape of the argument or the name of its producer.
use super::super::super::bindings;
use super::*;
use kinds::{Constructor as C, Head as H, Term};
mod signature;

// A cast needs separate evidence for the producer and the expectation.
// Only kind reconstruction may use an upper bound to fill an empty slot.
#[derive(Clone, Copy)]
enum Read<'a, 'd> {
    Inferred(&'a Driver<'d>),
    Supplied(&'a HashSet<Id>),
    Demand,
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug)]
pub(in super::super) struct Header {
    pub inputs: Vec<Option<Term>>,
    pub result: Option<Term>,
    pub show: Vec<Option<String>>,
}

impl Header {
    pub(in super::super) fn read(d: &Driver<'_>, f: &Definition) -> Option<Self> {
        if f.receiver.is_some() {
            return None;
        }
        // Direct list/option annotations quantify the leaf exactly as an
        // alias expanding to that collection does (§4.7).
        let collection = f.result.as_ref().is_some_and(|ty| {
            !ty.children()
                .any(|x| matches!(x.kind(), K::TypeArrowTail | K::BracketRow))
                && d.open_collection(ty)
                    .is_some_and(|(_, name)| name.is_some())
        });
        if !d.attached.kinds.active && !collection {
            return None;
        }
        // A term has no arrow or effect row. Reading a callback as a
        // constructor would keep only its input and discard the result.
        // Let the ordinary signature path share its endpoint binders.
        let mut selected = collection;
        let mut has_arrow_or_row = false;
        let mut represented_sequence = false;
        let mut higher = false;
        let mut value = |ty: &Node| {
            if ty
                .descendants()
                .any(|n| matches!(n.kind(), K::TypeArrowTail | K::BracketRow))
            {
                has_arrow_or_row = true;
                return None;
            }
            let term = Term::read(d, ty).ok()?;
            represented_sequence |= d.closed_sequence_structure(ty);
            if d.attached.kinds.constructor_header(d, ty) {
                selected = true;
                higher |= term.higher_order(d);
            }
            Some(term)
        };
        let mut args = Vec::new();
        for param in &f.params {
            args.push(match param {
                Param::Unit => Some(Term::known(C::Unit)),
                Param::Pattern {
                    node, effective, ..
                } => {
                    let bindings::BindingShape { annotation, .. } = effective.open(node)?;
                    annotation.as_ref().and_then(&mut value)
                }
            });
        }
        let result = f.result.as_ref().and_then(value);
        if !selected || ((has_arrow_or_row || represented_sequence) && !higher) {
            return None;
        }
        let show = args
            .iter()
            .chain([&result])
            .map(|v| v.as_ref().map(|t| t.text(d)))
            .collect();
        Some(Self {
            inputs: args,
            result,
            show,
        })
    }
}

#[derive(Clone)]
pub(super) struct Use {
    pub site: Node,
    pub arguments: Option<Vec<(Term, Id)>>,
}

impl Graph {
    pub(in super::super) fn remember_application(
        &mut self,
        root: Id,
        site: &Node,
        header: &Arc<Header>,
    ) {
        let arguments = (|| {
            let mut at = root;
            let mut args = Vec::new();
            for input in &header.inputs {
                let arrow = self.ports[at].arrow?;
                if let Some(term) = input
                    && !term.concrete()
                {
                    args.push((term.clone(), arrow.input));
                }
                at = arrow.output;
            }
            if let Some(result) = &header.result
                && !result.concrete()
            {
                args.push((result.clone(), at));
            }
            Some(args)
        })();
        self.remember_arguments(site, arguments);
    }

    pub(in super::super) fn remember_arguments(
        &mut self,
        site: &Node,
        arguments: Option<Vec<(Term, Id)>>,
    ) {
        self.applications.get_or_insert_default().push(Use {
            site: site.clone(),
            arguments,
        });
    }

    pub(in super::super) fn opaque_application(&mut self, id: Id, site: &Node) {
        self.opaque_applications
            .get_or_insert_default()
            .push((id, site.clone()));
    }

    // A projection is meaningful only after shape and bound closure.
    // Scalar joins are read as a whole, never by picking a producer.
    pub(in super::super) fn constructor_at(&self, d: &Driver<'_>, id: Id) -> Option<Term> {
        let mut left = TREE_LIMIT;
        self.read_type(Read::Inferred(d), id, kinds::Budget::new(&mut left))
    }

    pub(super) fn cast_term(&self, id: Id, supplied: Option<&HashSet<Id>>) -> Option<Term> {
        let mut left = TREE_LIMIT;
        let view = supplied.map_or(Read::Demand, Read::Supplied);
        let ty = self.read_type(view, id, kinds::Budget::new(&mut left))?;
        ty.concrete().then_some(ty)
    }

    fn read_type(&self, view: Read<'_, '_>, id: Id, mut fuel: kinds::Budget<'_>) -> Option<Term> {
        if let Read::Supplied(open) = view
            && self.has_open_source(id, open)
        {
            return None;
        }
        if self.ports[id].top {
            return Some(Term::known(C::Top));
        }
        if let Some(&item) = self.lists.get(&id) {
            return Some(Term::of(
                C::List,
                vec![self.read_type(view, item, fuel.descend()?)?],
            ));
        }
        if let Some((head, child)) = self.variants.get(&id) {
            let c = match head.owner {
                Nominal::Enum(i) => {
                    return Some(Term::of(
                        C::Enum(i),
                        vec![self.read_type(view, *child, fuel.descend()?)?],
                    ));
                }
                Nominal::MultiEnum(i) => C::Enum(i),
                Nominal::Projected(i) | Nominal::Struct { id: i, .. } => C::Structure(i),
                _ => return None,
            };
            let mut params = vec![];
            let description = self.enum_parameters.as_ref().and_then(|all| all.get(&c));
            let arity = match view {
                Read::Inferred(d) => c.arity(d),
                _ if head.layout.is_some() => head.layout.as_ref()?.arity,
                _ => self
                    .products
                    .get(child)?
                    .len()
                    .checked_sub(description.map_or(0, |s| s.fields.len()))?,
            };
            for i in 0..arity {
                let Some(&arg) = self.products.get(child)?.get(&Field::Index(i)) else {
                    params.push(Term::hole());
                    continue;
                };
                let value = if let Some(layout) = &head.layout {
                    if layout.stores_input(i) {
                        self.ports[arg].arrow?.output
                    } else if layout.invariant_parameter(i) {
                        *self.lists.get(&arg)?
                    } else {
                        arg
                    }
                } else {
                    arg
                };
                params.push(self.read_type(view, value, fuel.descend()?)?);
            }
            if let Some(spec) = description {
                let mut vars = spec.bind(&params);
                for (index, pattern) in spec.fields.iter().enumerate() {
                    let port = *self
                        .products
                        .get(child)?
                        .get(&Field::Index(params.len() + index))?;
                    let concrete = self.read_type(view, port, fuel.descend()?)?;
                    if !pattern.constrain(&concrete, &mut vars) {
                        return None;
                    }
                }
                for (key, &index) in &spec.slots {
                    params[index] = vars.remove(key)?;
                }
            }
            return Some(Term::of(c, params));
        }
        if let Some(fields) = self.products.get(&id) {
            if !product::tuple(fields) {
                return None;
            }
            let xs = (0..fields.len())
                .map(|i| self.read_type(view, *fields.get(&Field::Index(i))?, fuel.descend()?))
                .collect::<Option<Vec<_>>>()?;
            return Some(Term::of(
                if xs.is_empty() {
                    C::Unit
                } else {
                    C::Tuple(xs.len())
                },
                xs,
            ));
        }
        if self.ports[id].arrow.is_some() {
            return None;
        }
        let b = match view {
            Read::Demand => self.ports[id].upper?,
            Read::Supplied(_) => self.receiver_bound(id),
            Read::Inferred(_) => {
                let lower = self.receiver_bound(id);
                if lower == Bound::NEVER {
                    self.ports[id].upper.unwrap_or(lower)
                } else {
                    lower
                }
            }
        };
        if b == Bound::NEVER {
            return Some(Term::hole());
        }
        if b == Bound::UNIT {
            return Some(Term::known(C::Unit));
        }
        let base = b.scalars.sole_atom()?;
        (b == Bound::scalar(base)).then(|| Term::known(C::Scalar(base)))
    }

    pub(in super::super) fn check_applications(&mut self, d: &Driver<'_>) -> Check<()> {
        if let Some(fields) = self.applied_fields.as_deref() {
            for (id, ty) in fields {
                if self.constructor_at(d, *id).is_none() {
                    return Err(d.locate(ty, mismatch(ty)));
                }
            }
        }
        if let Some(opaque) = self.opaque_applications.as_deref() {
            for (id, site) in opaque {
                // No concrete shape can be demanded of an abstract
                // application. Returning it unobserved is always valid.
                if !self.free_leaf(*id) || self.receiver_bound(*id) != Bound::NEVER {
                    return Err(d.locate(site, mismatch(site)));
                }
            }
        }
        let Some(mut uses) = self.applications.take() else {
            return Ok(());
        };
        let mut unresolved = Vec::new();
        for usage in uses.drain(..) {
            let mut vars = HashMap::new();
            let fail = || d.locate(&usage.site, mismatch(&usage.site));
            let mut open = false;
            for (pattern, id) in usage.arguments.as_ref().ok_or_else(fail)? {
                let actual = self.constructor_at(d, *id).ok_or_else(fail)?;
                open |= !actual.concrete();
                if !pattern.constrain(&actual, &mut vars) {
                    return Err(fail());
                }
            }
            if open {
                unresolved.push(usage);
            }
        }
        if !unresolved.is_empty() {
            self.applications = Some(Box::new(unresolved));
        }
        Ok(())
    }

    // Applied type parameters are opaque inside a universally
    // annotated function. Equal applications use the very same port.
    pub(in super::super) fn declare_higher(
        &mut self,
        d: &Driver<'_>,
        h: &Header,
        f: &Definition,
        names: &mut HashMap<String, Id>,
        now: Id,
    ) -> Option<(Id, Id)> {
        let result = h.result.as_ref()?;
        if !f.clauses.is_empty() {
            return None;
        }
        let mut binders = Vec::new();
        for (p, term) in f.params.iter().zip(&h.inputs) {
            let name = match p {
                Param::Unit => None,
                Param::Pattern {
                    node,
                    effective,
                    computation: false,
                    ..
                } => {
                    let shape = effective.open(node)?;
                    if !shape.aliases.is_empty() || shape.head.kind() != K::IdentifierPattern {
                        return None;
                    }
                    Some(identifier(&shape.head).ok()?)
                }
                _ => return None,
            };
            let term = term.as_ref()?;
            binders.push((name, term));
        }
        let mut body = HashMap::new();
        let mut inputs = Vec::new();
        // Only the type variables are shared. A scalar demand on the public
        // arrow must not be mistaken for evidence supplied by the body.
        let boundary = self.port();
        for (name, ty) in binders {
            let inside = self.term_port(d, ty, &mut body, true, Some(boundary))?;
            let mut public = body.clone();
            let mut outside = self.term_port(d, ty, &mut public, false, None)?;
            if matches!(ty.head, H::Param(_)) && inputs.contains(&outside) {
                // Keep separate actuals until constructor matching, so a
                // join cannot hide two different applications of one head.
                let rigid = outside;
                outside = self.port();
                self.flow(outside, rigid);
            }
            if let Some(name) = name
                && name != "_"
            {
                names.insert(name, inside);
            }
            inputs.push(outside);
        }
        let promised = self.term_port(d, result, &mut body, false, Some(boundary))?;
        let mut public = body.clone();
        let mut root = self.term_port(d, result, &mut public, true, None)?;
        for (i, arg) in inputs.into_iter().rev().enumerate() {
            let latent = if i == 0 { now } else { self.row() };
            root = self.arrow(arg, root, latent);
        }
        // A group uses this member at one type, so it has no instances.
        self.quantified
            .extend(body.into_values().map(|id| (id, Vec::new())));
        self.signed.insert(root);
        Some((root, promised))
    }
}

impl Graph {
    pub(in super::super) fn check_structure_at(&mut self, id: Id, site: &Node) {
        self.applied_fields
            .get_or_insert_default()
            .push((id, site.clone()));
    }

    pub(in super::super) fn annotate_structure(
        &mut self,
        d: &Driver<'_>,
        id: Id,
        term: &Term,
        vars: &mut HashMap<String, Id>,
    ) -> Option<()> {
        let target = self.annotated_component(d, term, vars)?;
        let (head, item) = self.variants.get(&target)?.clone();
        self.annotate_variant(id, head, item);
        Some(())
    }

    pub(super) fn annotated_term(&mut self, d: &Driver<'_>, term: &Term) -> Option<Id> {
        self.annotated_component(d, term, &mut HashMap::new())
    }

    pub(in super::super) fn annotated_component(
        &mut self,
        d: &Driver<'_>,
        term: &Term,
        vars: &mut HashMap<String, Id>,
    ) -> Option<Id> {
        // Like a direct scalar annotation, each fixed leaf both supplies
        // and demands its written type. Existing binders retain their ports.
        let start = self.ports.len();
        let target = self.term_port(d, term, vars, false, None)?;
        for slot in start..self.ports.len() {
            if let Some(bound) = self.ports[slot].upper {
                self.annotate(slot, bound);
            }
        }
        Some(target)
    }

    // A concrete field application is checked with the same input and
    // output polarity as an ordinary occurrence of the saturated type.
    pub(in super::super) fn term_port(
        &mut self,
        d: &Driver<'_>,
        t: &Term,
        vars: &mut HashMap<String, Id>,
        provided: bool,
        rigid: Option<Id>,
    ) -> Option<Id> {
        let mut left = TREE_LIMIT;
        self.build_type(d, t, vars, provided, rigid, kinds::Budget::new(&mut left))
    }

    fn build_type(
        &mut self,
        d: &Driver<'_>,
        t: &Term,
        vars: &mut HashMap<String, Id>,
        provided: bool,
        rigid: Option<Id>,
        mut fuel: kinds::Budget<'_>,
    ) -> Option<Id> {
        let c = match &t.head {
            H::Hole => return Some(self.port()),
            H::Param(name) => {
                let key = if t.args.is_empty() {
                    name.clone()
                } else {
                    t.text(d)
                };
                return Some(*vars.entry(key).or_insert_with(|| match rigid {
                    Some(boundary) => self.rigid(boundary),
                    None => self.port(),
                }));
            }
            H::Known(c) => *c,
        };
        if t.args.len() != c.arity(d) {
            return None;
        }
        match c {
            C::Top => {
                let id = self.port();
                self.annotate_top(id);
                Some(id)
            }
            C::Scalar(_) | C::Unit => {
                let bound = if let C::Scalar(b) = c {
                    Bound::scalar(b)
                } else {
                    Bound::UNIT
                };
                let id = self.port();
                if provided {
                    self.supply(id, bound);
                } else {
                    self.require(id, bound);
                }
                Some(id)
            }
            C::List => {
                let center =
                    self.build_type(d, &t.args[0], vars, provided, rigid, fuel.descend()?)?;
                Some(self.list(center, provided))
            }
            C::Enum(i) => {
                let mut args = Vec::with_capacity(t.args.len());
                let higher = d.attached.kinds.higher.get(&c);
                for (index, term) in t.args.iter().enumerate() {
                    args.push(if higher.is_some_and(|h| h[index]) {
                        self.port()
                    } else {
                        self.build_type(d, term, vars, provided, rigid, fuel.descend()?)?
                    });
                }
                if let Some(spec) = d.attached.kinds.parameters(c) {
                    let binding = spec.bind(&t.args);
                    for ty in &spec.fields {
                        let field = ty.subst(&binding);
                        args.push(self.build_type(
                            d,
                            &field,
                            vars,
                            provided,
                            rigid,
                            fuel.descend()?,
                        )?);
                    }
                }
                Some(self.enumeration(i, d.types.enum_name(i), &args, provided))
            }
            C::Tuple(_) => {
                let tuple = self.port();
                let mut fields = Product::new();
                for (i, x) in t.args.iter().enumerate() {
                    fields.insert(
                        Field::Index(i),
                        self.build_type(d, x, vars, provided, rigid, fuel.descend()?)?,
                    );
                }
                self.product(tuple, fields, provided);
                Some(tuple)
            }
            C::Structure(key) => {
                let (name, layout) = d.attached.layout_by_id(key)?;
                let mut params = Product::new();
                let higher = d.attached.kinds.higher.get(&c);
                for (i, term) in t.args.iter().enumerate() {
                    if layout.rows[i] {
                        return None;
                    }
                    let port = if higher.is_some_and(|h| h[i]) {
                        // This port has no value representation. The fully
                        // applied occurrences below carry the actual shapes.
                        self.port()
                    } else {
                        self.build_type(d, term, vars, provided, rigid, fuel.descend()?)?
                    };
                    params.insert(
                        Field::Index(i),
                        self.nominal_slot(layout, i, port, provided),
                    );
                }
                if let Some(spec) = d.attached.kinds.parameters(c) {
                    let binding = spec.bind(&t.args);
                    for (i, ty) in spec.fields.iter().enumerate() {
                        let field = ty.subst(&binding);
                        let output =
                            self.build_type(d, &field, vars, provided, rigid, fuel.descend()?)?;
                        params.insert(Field::Index(layout.arity + i), output);
                    }
                }
                let tuple = self.port();
                self.product(tuple, params, provided);
                Some(self.variant(
                    Head {
                        owner: Nominal::projected(name, layout.id),
                        name: name.clone(),
                        layout: Some(layout.clone()),
                    },
                    tuple,
                    provided,
                ))
            }
        }
    }
}
