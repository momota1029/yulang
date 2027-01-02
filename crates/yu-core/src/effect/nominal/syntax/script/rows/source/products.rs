//! Construct products strictly and keep the latent ports on each
//! component. Destructuring a value imposes a demand on that value.
use super::super::super::product as syntax;
use super::*;
use crate::effect::nominal::syntax::children;

pub(super) fn annotate(
    d: &Driver<'_>,
    g: &mut Graph,
    id: Id,
    group: Node,
    site: ValueSite,
    variables: &mut HashMap<String, Id>,
) -> Option<()> {
    let input = site.input();
    let signature = effects::packet::Payload::annotated_product(&group, d, site.header()).ok()?;
    // Share the enclosing declaration's variables across all tagged
    // fields and both views, even when no field is projected.
    let mut callbacks = Callbacks {
        values: std::mem::take(variables),
        ..Callbacks::default()
    };
    let accepted = columns(
        d,
        g,
        id,
        &signature,
        Mode::Annotation { input },
        &mut callbacks,
    )
    .and_then(|()| {
        if input {
            // The body must admit every well-typed value, including all
            // combinations of missing fields at each level.
            let sample = g.port();
            columns(d, g, sample, &signature, Mode::Provided, &mut callbacks)?;
            g.flow(sample, id);
        }
        Some(())
    });
    *variables = callbacks.values;
    accepted?;
    if group.kind() == K::NamedRecordType {
        g.closed_record_annotations.insert(id, group);
    }
    Some(())
}

// Read the written field, not the solved port: a write can itself supply
// a lower bound, and a later call must not choose the cell's representation.
pub(super) fn required_scalar_field(
    d: &Driver<'_>,
    record: &Node,
    path: &[Node],
) -> Option<(Node, Base)> {
    let ty = d.required_written_field(record, path)?;
    let base = super::primitive(d, &ty)?.scalars.sole_atom()?;
    Some((ty, base))
}

// Senders must supply every required path. A handler may assume only
// the declared shape, including when the syntactic arm has no sender.
pub(super) fn shape(
    d: &Driver<'_>,
    g: &mut Graph,
    id: Id,
    signature: &effects::packet::Payload,
    provided: bool,
) -> Option<()> {
    columns(
        d,
        g,
        id,
        signature,
        if provided {
            Mode::Provided
        } else {
            Mode::Demand
        },
        &mut Callbacks::default(),
    )
}

#[derive(Default)]
pub(super) struct Callbacks {
    values: HashMap<String, Id>,
    rows: HashMap<String, Id>,
    pub(super) latent: Vec<(usize, Id)>,
    local_rows: Vec<Id>,
    boundary: Option<(Id, Id)>,
}

impl Callbacks {
    pub(super) fn arm(result: Id, now: Id) -> Self {
        Self {
            boundary: Some((result, now)),
            ..Self::default()
        }
    }

    pub(super) fn demand(
        &mut self,
        d: &Driver<'_>,
        g: &mut Graph,
        op: usize,
        actual: Id,
    ) -> Option<()> {
        let demand = g.port();
        columns(
            d,
            g,
            demand,
            d.effects.catalog.signature(op),
            Mode::Demand,
            self,
        )?;
        g.flow(actual, demand);
        Some(())
    }

    pub(super) fn close(self, g: &mut Graph, out: Id) {
        if let Some((_, now)) = self.boundary
            && !self.local_rows.is_empty()
        {
            g.local_rows.push((self.local_rows, now, out));
        }
        for id in self.values.into_values() {
            g.close_rigid(id, out);
        }
    }

    pub(super) fn open(&mut self, d: &Driver<'_>, g: &mut Graph, op: usize) -> Option<Id> {
        let id = g.port();
        columns(
            d,
            g,
            id,
            d.effects.catalog.signature(op),
            Mode::Provided,
            self,
        )?;
        Some(id)
    }

    fn port(
        &mut self,
        g: &mut Graph,
        ty: &effects::packet::MemberType,
        provided: bool,
    ) -> Option<Id> {
        use effects::packet::{Latent, MemberType};
        match ty {
            MemberType::Fixed(ty) => leaf(g, ty.payload()?, provided),
            MemberType::Local(name) => {
                Some(*self.values.entry(name.clone()).or_insert_with(|| {
                    if let Some((result, _)) = self.boundary {
                        g.rigid(result)
                    } else {
                        g.port()
                    }
                }))
            }
            MemberType::Arrow(arg, row, ret) => {
                let input = self.port(g, arg, !provided)?;
                let output = self.port(g, ret, provided)?;
                let latent = match row {
                    Latent::Pure => {
                        let id = g.row();
                        if !provided {
                            g.pure_rows.push(id);
                        }
                        id
                    }
                    Latent::Parameter(slot) => {
                        if let Some(&(_, id)) = self.latent.iter().find(|(n, _)| n == slot) {
                            id
                        } else {
                            let id = g.row();
                            self.latent.push((*slot, id));
                            id
                        }
                    }
                    Latent::Named(name) => {
                        *self.rows.entry(name.clone()).or_insert_with(|| g.row())
                    }
                    Latent::Glob => {
                        let id = g.row();
                        g.grants.insert(
                            id,
                            Grant {
                                permission: Permission::Glob,
                                names: vec!["_".into()],
                                ..Grant::default()
                            },
                        );
                        id
                    }
                };
                if self.boundary.is_some() && matches!(row, Latent::Named(_) | Latent::Glob) {
                    self.local_rows.push(latent);
                }
                let arrow = g.arrow(input, output, latent);
                if !provided {
                    g.callable(arrow);
                }
                Some(arrow)
            }
        }
    }
}

#[derive(Clone, Copy)]
enum Mode {
    Provided,
    Demand,
    Annotation { input: bool },
}

pub(super) fn annotate_leaf(g: &mut Graph, id: Id, ty: Payload, provided: bool) -> Option<()> {
    match ty {
        Payload::Top => g.annotate_top(id),
        Payload::Scalar(b) => g.annotate(id, b),
        Payload::List(item) => g.pin_list(id, item, provided),
        Payload::Packet(_)
        | Payload::Reply(_)
        | Payload::Record(_)
        | Payload::Enum(_)
        | Payload::IoResult(_)
        | Payload::IoPair(_)
        | Payload::NetResult(_)
        | Payload::SystemResult(..)
        | Payload::Local(_)
        | Payload::Parameter(_) => {
            return None;
        }
    }
    Some(())
}

pub(super) fn leaf(g: &mut Graph, ty: Payload, provided: bool) -> Option<Id> {
    match ty {
        Payload::Top => {
            let id = g.port();
            g.annotate_top(id);
            Some(id)
        }
        Payload::Scalar(b) if provided => Some(g.literal(b)),
        Payload::Scalar(b) => {
            let id = g.port();
            g.require(id, b);
            Some(id)
        }
        Payload::List(item) => {
            let id = g.port();
            g.pin_list(id, item, provided);
            Some(id)
        }
        Payload::Packet(_)
        | Payload::Reply(_)
        | Payload::Record(_)
        | Payload::Enum(_)
        | Payload::IoResult(_)
        | Payload::IoPair(_)
        | Payload::NetResult(_)
        | Payload::SystemResult(..)
        | Payload::Local(_)
        | Payload::Parameter(_) => None,
    }
}

pub(super) fn annotate_endpoint(
    d: &Driver<'_>,
    g: &mut Graph,
    id: Id,
    ty: Payload,
    provided: bool,
) -> Option<()> {
    if matches!(ty, Payload::Record(_) | Payload::Enum(_)) {
        let declared = endpoint(d, g, ty, provided)?;
        if provided {
            g.flow(declared, id);
            // The supplied result must fit also when nothing calls it.
            let required = endpoint(d, g, ty, false)?;
            g.flow(id, required);
        } else {
            g.declared_input(id, declared);
            g.flow(id, declared);
        }
        Some(())
    } else {
        annotate_leaf(g, id, ty, provided)
    }
}

pub(super) fn endpoint(d: &Driver<'_>, g: &mut Graph, ty: Payload, provided: bool) -> Option<Id> {
    match ty {
        Payload::Record(id) => nominal(d, g, id, provided),
        // A recursive return type is one nominal head, not another
        // expansion of the constructor's fields.
        Payload::Enum(owner) => Some(g.enumeration(owner, d.types.enum_name(owner), &[], provided)),
        other => leaf(g, other, provided),
    }
}

// A stored arrow's row bounds its calls. Constructing the enclosing
// record does not perform any of the operations in that bound.
pub(super) fn closed_field(d: &Driver<'_>, g: &mut Graph, ty: &Node, provided: bool) -> Option<Id> {
    let Some(arrow) = ty.last_child().filter(|t| t.kind() == K::TypeArrowTail) else {
        let field = g.port();
        annotate_value(d, g, field, ty, provided)?;
        if provided {
            g.supply_field(field);
        }
        return Some(field);
    };
    let result = one(&arrow, K::TypeExpression).ok()?;
    let ops = annotation(&result)
        .map(|row| attached::Contract::fixed_row(&d.effects.catalog, &row))
        .transpose()
        .ok()?
        .unwrap_or_default();
    let cb = d.open_callback(ty, arrow).ok()?;
    let input = endpoint(d, g, cb.input?, !provided)?;
    let output = endpoint(d, g, cb.output?, provided)?;
    Some(closed_arrow(g, input, output, &ops, provided))
}

pub(super) fn method_argument(
    g: &mut Graph,
    argument: &effects::MethodArgument,
    provided: bool,
) -> Option<Id> {
    use effects::ArgumentShape;
    match argument.shape() {
        ArgumentShape::Value(t) => leaf(g, t, provided),
        ArgumentShape::Function(arg, ret, ops) => {
            let input = leaf(g, arg, !provided)?;
            let output = leaf(g, ret, provided)?;
            Some(closed_arrow(g, input, output, ops, provided))
        }
    }
}

// MethodCallbacks.fits_arrow. The callee may use the whole bound.
// A caller may supply a smaller row. Never emit it on selection.
fn closed_arrow(g: &mut Graph, input: Id, output: Id, ops: &[Operation], provided: bool) -> Id {
    let latent = g.row();
    let field = g.arrow(input, output, latent);
    if provided {
        for op in ops {
            g.emit(op.clone(), latent);
        }
    } else {
        g.callable(field);
        let keys = ops.iter().map(|op| (op.parent, op.op)).collect();
        g.check_stored_row(latent, keys, false);
    }
    field
}

pub(super) fn construct_closed(
    d: &Driver<'_>,
    g: &mut Graph,
    name: &str,
    record: Id,
) -> Option<Id> {
    let mut columns = Product::new();
    for (key, annotation) in &d.shapes.get(name)?.ordered {
        let field = closed_field(d, g, annotation.as_ref()?, false)?;
        columns.insert(Field::Name(key.clone()), field);
    }
    let demand = g.port();
    g.product(demand, columns, false);
    let record = g.expected(record, demand);
    g.flow(record, demand);
    nominal(d, g, d.attached.layouts.get(name)?.id, true)
}

pub(in super::super) fn opaque(g: &mut Graph, name: &'static str, provided: bool) -> Id {
    let head = Head {
        owner: Nominal::Opaque(name),
        name: name.into(),
        layout: None,
    };
    let args = g.port();
    g.product(args, Product::new(), provided);
    g.variant(head, args, provided)
}

pub(super) fn element(d: &Driver<'_>, g: &mut Graph, element: attached::Upper) -> Option<Id> {
    match element {
        attached::Upper::Scalar(base) => Some(g.literal(Bound::scalar(base))),
        attached::Upper::Nominal(id) => nominal(d, g, id, true),
    }
}

pub(super) fn nominal(d: &Driver<'_>, g: &mut Graph, id: usize, provided: bool) -> Option<Id> {
    let (name, layout) = d.attached.layout_by_id(id)?;
    if let Some(key) = text::opaque(name) {
        return Some(opaque(g, key, provided));
    }
    let head = Head {
        owner: Nominal::Projected(id),
        name: name.clone(),
        layout: Some(layout.clone()),
    };
    let args = g.port();
    g.product(args, Product::new(), provided);
    Some(g.variant(head, args, provided))
}

fn columns(
    d: &Driver<'_>,
    g: &mut Graph,
    id: Id,
    signature: &effects::packet::Payload,
    mode: Mode,
    callbacks: &mut Callbacks,
) -> Option<()> {
    use effects::packet::{Column, Payload};
    let provided = matches!(mode, Mode::Provided);
    if let Payload::Member(ty) = signature {
        let f = callbacks.port(g, ty, provided)?;
        if provided {
            if let Some((result, now)) = callbacks.boundary
                && g.is_arrow(f)
            {
                // The declared arrow carries the permission. The pattern's
                // local alias can have a different (forwarded) latent port.
                let root = g.arrow(f, result, now);
                g.boundaries.push(root);
            }
            g.flow(f, id);
        } else {
            g.flow(id, f);
        }
        return Some(());
    }
    let mut fields = Product::new();
    let mut visit = |key: Field, col: &Column| {
        if col.optional {
            g.optional.entry(id).or_default().insert(key.clone());
        }
        let item = if col.top() {
            let port = g.port();
            g.annotate_top(port);
            port
        } else if let Some(ty) = col.structural_annotation() {
            let port = g.port();
            annotate_value(d, g, port, ty, provided)?;
            port
        } else if let Some((key, path)) = col.open() {
            let input = provided || matches!(mode, Mode::Annotation { input: true });
            let leaf = g.header_variable(&mut callbacks.values, key.map(str::to_owned), input)?;
            if path.is_empty() {
                leaf
            } else {
                let port = g.port();
                data_fields::bind_collection(d, g, port, path, leaf, provided)?;
                port
            }
        } else if col.headers() {
            let name = leaf(
                g,
                super::super::Payload::Scalar(Bound::scalar(Base::Str)),
                provided,
            )?;
            let value = opaque(g, text::BYTES, provided);
            let item = g.port();
            g.product(
                item,
                [(Field::Index(0), name), (Field::Index(1), value)].into(),
                provided,
            );
            g.list(item, provided)
        } else if let Some(tags) = col.tags() {
            let port = g.port();
            let input = provided || matches!(mode, Mode::Annotation { input: true });
            symbols::annotate(d, g, port, tags, &mut callbacks.values, input)?;
            port
        } else if let Some(nested) = col.nested() {
            let port = g.port();
            columns(d, g, port, nested, mode, callbacks)?;
            port
        } else if let Some(item) = col.array_element() {
            // The declared field and its input witness carry the same head.
            let port = g.port();
            g.pin_array(port, Bound::scalar(item), provided);
            port
        } else if matches!(mode, Mode::Annotation { .. }) {
            let port = g.port();
            annotate_leaf(g, port, col.leaf()?, false)?;
            port
        } else {
            endpoint(d, g, col.leaf()?, provided)?
        };
        fields.insert(key, item);
        Some(())
    };
    match signature {
        Payload::Tuple(items) => {
            for (index, col) in items.iter().enumerate() {
                visit(Field::Index(index), col)?;
            }
        }
        Payload::Record(items) => {
            for (name, col) in items.iter() {
                visit(Field::Name(name.clone()), col)?;
            }
        }
        _ => return None,
    }
    if matches!(mode, Mode::Annotation { .. }) {
        g.record_presence(id, &fields);
    }
    g.product(id, fields, provided);
    Some(())
}

// Bind patterns left to right while allocating the recursive group.
// Lower each expression after all peer functions have an entry.
pub(super) struct Fallback {
    scope: LexicalPorts,
    body: Node,
    value: Id,
    effects: Id,
}

pub(super) fn bind(
    g: &mut Graph,
    names: &mut LexicalPorts,
    pat: &Node,
    value: Id,
    stage: Id,
    defaults: &mut Vec<Fallback>,
) -> Option<()> {
    bind_value(g, names, pat, value, stage, defaults, None, None, None)
}

fn bind_value(
    g: &mut Graph,
    names: &mut LexicalPorts,
    pat: &Node,
    value: Id,
    stage: Id,
    defaults: &mut Vec<Fallback>,
    actual: Option<Id>,
    declaration: Option<(&Driver<'_>, bool)>,
    mut view: Option<Rc<defaults::BindingPath>>,
) -> Option<()> {
    if let Some(name) = bindings::bare_parameter(pat) {
        if name != "_" {
            g.name_projection(value, actual);
            names.insert(name, value);
        }
        return Some(());
    }
    let bindings::BindingShape {
        head,
        annotation,
        aliases,
    } = bindings::BindingShape::read(pat).ok()?;
    let mut value = value;
    let mut actual = actual;
    if let Some(ty) = annotation {
        let (d, _) = declaration?;
        if head.kind() == K::ListPattern && primitive(d, &ty).is_some() {
            return None;
        }
        let declared = g.port();
        annotate_value(d, g, declared, &ty, false)?;
        g.note_strict_binding_view(declared, &ty);
        let checked = g.expected(value, declared);
        g.flow(checked, declared);
        value = declared;
        actual = None;
        view = None;
    }
    bind_head(
        g,
        names,
        &head,
        value,
        stage,
        defaults,
        actual,
        declaration,
        view,
    )?;
    bind_aliases(g, names, aliases, value, actual);
    Some(())
}

/// The subject is evaluated once. Every alternative uses its shared
/// indexed ports, and each name sees the join of its possible bindings.
pub(super) fn bind_tuple_choices(
    g: &mut Graph,
    names: &mut LexicalPorts,
    plan: super::super::super::patterns::TupleBinding,
    value: Id,
) {
    use super::super::super::super::branch::decision::pattern::Atom;
    let arity = plan.branches[0].fields.len();
    let mut fields = Product::new();
    for i in 0..arity {
        let key = Field::Index(i);
        let item = g
            .products
            .get(&value)
            .and_then(|fields| fields.get(&key))
            .copied()
            .unwrap_or_else(|| g.port());
        fields.insert(key, item);
    }
    let mut joined = std::collections::BTreeMap::<String, Id>::new();
    for branch in plan.branches {
        let mut bind = |g: &mut Graph, name: String, item: Id| {
            let item = if let Some(previous) = joined.get(&name).copied() {
                if previous == item {
                    item
                } else {
                    g.join_values(previous, item)
                }
            } else {
                item
            };
            joined.insert(name, item);
        };
        for (i, part) in branch.fields.into_iter().enumerate() {
            let item = fields[&Field::Index(i)];
            match &part.choices[0] {
                Atom::Bind(_) => (),
                Atom::Int { .. } => g.require(item, Bound::scalar(Base::Int)),
                Atom::Bit(_) => g.require(item, Bound::scalar(Base::Bool)),
            }
            for name in part.binders {
                bind(g, name, item);
            }
        }
        for name in branch.aliases {
            bind(g, name, value);
        }
    }
    let demand = g.port();
    g.product(demand, fields, false);
    g.flow(value, demand);
    names.extend(joined);
}

pub(super) fn bind_aliases(
    g: &mut Graph,
    names: &mut LexicalPorts,
    aliases: Vec<(String, Node)>,
    value: Id,
    actual: Option<Id>,
) {
    for (name, _) in aliases {
        g.name_projection(value, actual);
        names.insert(name, value);
    }
}

// Unsupported layouts may fall back to body specialization. That must not hide
// a refutable list binding in a different field of an uncalled declaration.
// Visit only binding positions: a default expression can contain a genuine case.
fn check_list_leaves(d: &Driver<'_>, pattern: &Node) -> Check<()> {
    let mut todo = vec![pattern.clone()];
    while let Some(p) = todo.pop() {
        match p.kind() {
            K::Pattern | K::RecordPatternField | K::RecordPatternSpreadItem => {
                todo.extend(
                    p.first_child()
                        .filter(|n| p.kind() == K::Pattern || n.kind() == K::Pattern),
                );
            }
            K::ParenthesizedPattern | K::RecordPattern => todo.extend(p.children()),
            K::ListPattern => {
                d.whole_list_binding_name(&p)?;
                // An annotation on mere grouping still checks this list;
                // one on a surrounding product checks the product instead.
                let mut head = p;
                while let Some(pattern) = head.parent().filter(|n| n.kind() == K::Pattern) {
                    if let Some(ty) = pattern
                        .children()
                        .find(|n| n.kind() == K::PatternTypeAnnotation)
                        .and_then(|ann| one(&ann, K::TypeExpression).ok())
                        && primitive(d, &ty).is_some()
                    {
                        return Err(super::super::super::mismatch(&ty));
                    }
                    let Some(group) = pattern
                        .parent()
                        .filter(|n| n.kind() == K::ParenthesizedPattern && !syntax::comma(n))
                    else {
                        break;
                    };
                    head = group;
                }
            }
            _ => {}
        }
    }
    Ok(())
}

pub(super) fn bind_parameter_head(
    d: &Driver<'_>,
    g: &mut Graph,
    names: &mut LexicalPorts,
    head: &Node,
    value: Id,
    stage: Id,
    defaults: &mut Vec<Fallback>,
) -> Option<Check<()>> {
    match bind_head(
        g,
        names,
        head,
        value,
        stage,
        defaults,
        None,
        Some((d, false)),
        None,
    ) {
        Some(()) => Some(Ok(())),
        None => check_list_leaves(d, head).err().map(Err),
    }
}

fn bind_head(
    g: &mut Graph,
    names: &mut LexicalPorts,
    head: &Node,
    value: Id,
    stage: Id,
    defaults: &mut Vec<Fallback>,
    actual: Option<Id>,
    declaration: Option<(&Driver<'_>, bool)>,
    view: Option<Rc<defaults::BindingPath>>,
) -> Option<()> {
    let mut fields = Product::new();
    match head.kind() {
        K::IdentifierPattern if tokens(head).count() == 1 => {
            if declaration.is_some()
                && let Some(key) = references::key(head)
            {
                // Like a direct & binder, require a reference but retain
                // the original projected port and canonical alias key.
                let expected = g.reference_parameter();
                g.flow(value, expected);
                g.name_projection(value, actual);
                names.insert(key, value);
                return Some(());
            }
            let name = identifier(head).ok()?;
            if matches!(name.as_str(), "true" | "false") {
                return None;
            }
            if name != "_" {
                g.name_projection(value, actual);
                names.insert(name, value);
            }
            return Some(());
        }
        K::ListPattern => {
            let (d, _) = declaration?;
            let name = d.whole_list_binding_name(head).ok()?;
            let item = g.port();
            let list = g.list(item, false);
            g.flow(value, list);
            if let Some(name) = name {
                g.name_projection(value, actual);
                names.insert(name, value);
            }
            return Some(());
        }
        K::ParenthesizedPattern => {
            if head.first_child().is_none() {
                g.require(value, Bound::UNIT);
                return Some(());
            }
            if !syntax::comma(head)
                && let Ok(p) = one(head, K::Pattern)
            {
                return bind_value(
                    g,
                    names,
                    &p,
                    value,
                    stage,
                    defaults,
                    actual,
                    declaration,
                    view,
                );
            }
            for (i, p) in head.children().enumerate() {
                let key = Field::Index(i);
                let field = actual.and_then(|id| g.direct_bound_field(id, &key));
                let item = g.port();
                let child = view
                    .as_ref()
                    .map(|p| Rc::new(defaults::BindingPath::Field(p.clone(), key.clone())));
                bind_value(
                    g,
                    names,
                    &p,
                    item,
                    stage,
                    defaults,
                    field,
                    declaration,
                    child,
                )?;
                fields.insert(key, item);
            }
        }
        K::RecordPattern => {
            let demand = g.port();
            for field in head.children() {
                if field.kind() == K::RecordPatternSpreadItem {
                    // §3b.3 binds the whole record, including named fields.
                    bind_value(
                        g,
                        names,
                        &one(&field, K::Pattern).ok()?,
                        value,
                        stage,
                        defaults,
                        actual,
                        declaration,
                        view.clone(),
                    )?;
                    continue;
                }
                if field.kind() != K::RecordPatternField {
                    return None;
                }
                let key = identifier(&field).ok()?;
                let column = Field::Name(key.clone());
                let item = g.port();
                let mut parts = field.children().peekable();
                let nested = parts.next_if(|n| n.kind() == K::Pattern);
                let (bound, field, child) = if let Some(body) =
                    parts.next_if(|n| n.kind() == K::OperatorChain)
                {
                    if declaration.is_some_and(|(_, track_defaults)| track_defaults) {
                        g.binding_defaults.push(defaults::BindingDefault {
                            value,
                            key: column.clone(),
                            site: field.clone(),
                            view: view.clone(),
                            lambda_inputs: Vec::new(),
                        });
                    }
                    let result = g.port();
                    let row = g.row();
                    defaults.push(Fallback {
                        scope: names.clone(),
                        body,
                        value: result,
                        effects: row,
                    });
                    let bound = g.or_else(demand, column.clone(), item, result, Some((row, stage)));
                    g.representation_site(bound, &field);
                    (bound, None, None)
                } else {
                    g.note_strict_binding_field(value, &column, &field);
                    (
                        item,
                        actual.and_then(|id| g.direct_bound_field(id, &column)),
                        view.as_ref().map(|p| {
                            Rc::new(defaults::BindingPath::Field(p.clone(), column.clone()))
                        }),
                    )
                };
                if parts.next().is_some() {
                    return None;
                }
                if let Some(p) = nested {
                    bind_value(
                        g,
                        names,
                        &p,
                        bound,
                        stage,
                        defaults,
                        field,
                        declaration,
                        child,
                    )?;
                } else if key != "_" {
                    g.name_projection(bound, field);
                    names.insert(key, bound);
                }
                if fields.insert(column, item).is_some() {
                    return None;
                }
            }
            g.product(demand, fields, false);
            g.flow(value, demand);
            return Some(());
        }
        _ => return None,
    }
    let demand = g.port();
    g.product(demand, fields, false);
    g.flow(value, demand);
    Some(())
}

impl Source<'_, '_> {
    // §4.2. Reuse the very same product constraints as a local binding.
    // Unsupported patterns do not publish partially collected names.
    pub(super) fn declaration_ports(
        &mut self,
        pat: &Node,
        value: Id,
        now: Id,
        slots: &mut LexicalPorts,
    ) {
        // A bare declaration introduces the value itself. Nested fields
        // can instead inherit the weak identity of a different port.
        if let Some(name) = bindings::bare_parameter(pat)
            && !self.d.checked_scalar_bindings.contains_key(pat)
        {
            if name != "_" {
                slots.insert(name, value);
            }
            return;
        }
        // A $ binding has a sigil token and exports no immutable name.
        // Solve the written type of a mutable product or list just as
        // for a local binding. Its initializer alone can be narrower.
        if let Some(head) = pat.first_child()
            && head.kind() == K::IdentifierPattern
            && tokens(&head)
                .next()
                .is_some_and(|t| t.kind() == K::SigilIdentifier && t.text().starts_with('$'))
        {
            if let Some(ann) = head.next_sibling() {
                if ann.kind() == K::PatternTypeAnnotation
                    && let Ok(ty) = one(&ann, K::TypeExpression)
                    && (self.d.is_list_annotation(&ty)
                        || ty.children().any(|n| {
                            matches!(n.kind(), K::NamedRecordType | K::ParenthesizedTypeGroup)
                        })
                        || self.d.types_at(&ty).aliases.record(&ty, false).is_some()
                        || self.d.types_at(&ty).aliases.plain_at(&ty).is_some())
                    && let Some(center) = self.ascribe(value, &ty)
                {
                    self.g.list_constructions.push((head, center));
                }
            } else {
                self.g.inferred_cell = Some(self.g.list_constructions.len());
                self.g.list_constructions.push((head, value));
            }
            return;
        }
        if let Ok([head, ann]) = children(pat, [K::IdentifierPattern, K::PatternTypeAnnotation]) {
            if let Ok(ty) = one(&ann, K::TypeExpression)
                && let Ok(name) = identifier(&head)
            {
                if let Some(port) = self.ascribe_binding(pat, value, &ty) {
                    slots.insert(name, port);
                }
            }
            return;
        }
        let mut defaults = Vec::new();
        // Track names only for strict projections; do not replace the
        // pattern's type demands with the source value's ports.
        let actual = (!self.g.shared.is_empty()
            && !pat.descendants().any(|n| {
                matches!(
                    n.kind(),
                    K::OperatorChain | K::RecordPatternSpreadItem | K::PatternTypeAnnotation
                )
            }))
        .then_some(value);
        if self
            .destructure(slots, pat, value, now, &mut defaults, actual)
            .is_none()
            || self.defaults(&defaults).is_none()
        {
            slots.clear();
        }
    }

    pub(super) fn destructure(
        &mut self,
        names: &mut LexicalPorts,
        pat: &Node,
        value: Id,
        stage: Id,
        defaults: &mut Vec<Fallback>,
        actual: Option<Id>,
    ) -> Option<()> {
        if let Some(plan) = self.d.checked_scalar_bindings.get(pat) {
            let declared = self.g.port();
            annotate_value(self.d, self.g, declared, &plan.ty, false)?;
            self.g.note_strict_binding_view(declared, &plan.ty);
            let checked = self.g.expected(value, declared);
            self.g.flow(checked, declared);
            names.extend(plan.names.iter().map(|name| (name, declared)));
            return Some(());
        }
        match self.d.tuple_binding(pat) {
            Ok(Some(plan)) => {
                bind_tuple_choices(self.g, names, plan, value);
                return Some(());
            }
            Ok(None) => (),
            Err(e) => {
                self.schedule.invalid = Some(self.d.locate(pat, e));
                return None;
            }
        }
        let view = (!self.g.result_record_views.is_empty())
            .then(|| Rc::new(defaults::BindingPath::Value(value)));
        let bound = bind_value(
            self.g,
            names,
            pat,
            value,
            stage,
            defaults,
            actual,
            Some((self.d, true)),
            view,
        );
        if bound.is_none()
            && let Err(e) = check_list_leaves(self.d, pat)
        {
            self.schedule.invalid = Some(self.d.locate(pat, e));
        }
        bound
    }

    pub(super) fn defaults(&mut self, defaults: &[Fallback]) -> Option<()> {
        for fallback in defaults {
            let mut src = self.scoped(&fallback.scope);
            let v = src.expr(&fallback.body, fallback.effects)?;
            self.g.flow(v, fallback.value);
        }
        Some(())
    }

    pub(super) fn parens(&mut self, n: &Node, now: Id) -> Option<Id> {
        let mut fields = n.children().peekable();
        let Some(first) = fields.next() else {
            return Some(self.g.literal(Bound::UNIT));
        };
        if fields.peek().is_none() && !syntax::comma(n) {
            let (id, exit) = self.completed_expression(&first, now)?;
            self.note_strict_exit(id, n, exit);
            return Some(id);
        }
        let mut items = Product::new();
        let mut exit = None;
        for (i, field) in std::iter::once(first).chain(fields).enumerate() {
            let (item, leaves) = self.completed_expression(&field, now)?;
            exit = exit.or(leaves);
            items.insert(Field::Index(i), item);
        }
        let id = self.g.port();
        self.g.product(id, items, true);
        self.note_strict_exit(id, n, exit);
        Some(id)
    }

    pub(super) fn record(&mut self, n: &Node, now: Id, argument: bool) -> Option<Id> {
        let mut record = product::Record::default();
        let mut sites = Product::new();
        let mut exit = None;
        for stmt in n
            .children()
            .filter(|s| s.kind() != K::BlockStatementSeparator)
        {
            let (key, rhs) = syntax::entry(&stmt).ok()?;
            // Evaluate every RHS, including hidden fields, in source order.
            let (item, leaves) = self.completed_expression(&rhs, now)?;
            exit = exit.or(leaves);
            if let Some(name) = key {
                let field = Field::Name(name);
                if argument && self.g.has_casts() {
                    sites.entry(field.clone()).or_insert((item, rhs));
                }
                record.field(field, item);
            } else {
                record.extend(self.g, item)?;
            }
        }
        let id = self.g.port();
        record.finish(self.g, id)?;
        if !sites.is_empty() {
            self.g.construction_fields(id, sites);
        }
        self.note_strict_exit(id, n, exit);
        Some(id)
    }

    pub(super) fn actual(&mut self, node: &Node, now: Id) -> Option<Id> {
        if let Some(record) = syntax::argument_record(node) {
            self.record(&record, now, true)
        } else {
            self.expr(node, now)
        }
    }
}
