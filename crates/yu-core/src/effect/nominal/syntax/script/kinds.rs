//! §§4.2, 6.1. Solve kinds before interpreting any applied variable as a
//! value. Keep one cell for every parameter of a named declaration, even
//! across mutually referring definitions. Ordinary first-order signatures
//! retain their existing demand and effect checks.
use super::*;
use solve::{Id, ROW, Solver, VALUE};
mod solve;
mod term;
mod values;
pub(super) use term::{Constructor, Head, Term};

#[derive(Default)]
pub(super) struct Registry {
    pub active: bool,
    expansions: HashMap<usize, Term>,
    declarations: Option<Box<Declarations>>,
    pub higher: HashMap<Constructor, Vec<bool>>,
    // Saturated occurrences, in tag and then field order. Constructors
    // use the same positions as patterns for the entire nominal family.
    pub enum_fields: HashMap<usize, Vec<(Rc<attached::Shape>, Node)>>,
    pub descriptions: Descriptions,
}

pub(super) type Descriptions = Option<Arc<HashMap<Constructor, Arc<Parameters>>>>;

impl Registry {
    pub fn parameters(&self, c: Constructor) -> Option<&Parameters> {
        self.descriptions.as_ref()?.get(&c).map(Arc::as_ref)
    }
}

// The checked interface must outlive syntax cursors. The first slots
// are the public parameters; the remaining ones witness applications.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug)]
pub(super) struct Parameters {
    pub slots: HashMap<String, usize>,
    pub fields: Vec<Term>,
}

impl Parameters {
    pub fn bind(&self, args: &[Term]) -> HashMap<String, Term> {
        self.slots
            .iter()
            .map(|(n, &i)| (n.clone(), args[i].clone()))
            .collect()
    }
}

pub(super) fn arguments(ty: &Node) -> impl Iterator<Item = Node> {
    ty.children()
        .filter(|n| n.kind() == K::TypeApplyArgument)
        .filter_map(|a| a.first_child())
}

pub(super) fn applied(ty: &Node) -> bool {
    tokens(ty)
        .next()
        .is_some_and(|t| t.kind() == K::SigilIdentifier)
        && arguments(ty).next().is_some()
}

// Traverse only declaration signatures when looking for higher kinds.
// The green scan never retains an editor cursor for an ordinary signature.
fn contains_application(n: &rowan::GreenNodeData) -> bool {
    let mut stack = smallvec::SmallVec::<[&rowan::GreenNodeData; 12]>::new();
    stack.push(n);
    while let Some(node) = stack.pop() {
        if node.kind() == K::TypeExpression.into()
            && node
                .children()
                .any(|t| t.kind() == K::SigilIdentifier.into())
            && node
                .children()
                .any(|t| t.kind() == K::TypeApplyArgument.into())
        {
            return true;
        }
        stack.extend(node.children().filter_map(|c| c.into_node()));
    }
    false
}

struct Declarations {
    kinds: solve::Closed,
    named: HashMap<Constructor, Vec<Id>>,
    aliases: HashMap<usize, Vec<Id>>,
}

#[derive(Default)]
struct Context {
    solver: Solver,
    named: HashMap<Constructor, Vec<Id>>,
    aliases: HashMap<usize, Vec<Id>>,
}

type Scope = HashMap<String, Id>;

impl Context {
    fn reopen(d: &Driver<'_>) -> Self {
        d.attached
            .kinds
            .declarations
            .as_deref()
            .map(|decl| Context {
                solver: decl.kinds.open(),
                named: decl.named.clone(),
                aliases: decl.aliases.clone(),
            })
            .unwrap_or_default()
    }

    fn parameter(&mut self, scope: &mut Scope, name: &str, origin: &Node) -> Id {
        *scope
            .entry(name.to_owned())
            .or_insert_with(|| self.solver.fresh(origin))
    }

    fn head(&mut self, d: &Driver<'_>, c: Constructor) -> Id {
        if let Some(params) = self.named.get(&c) {
            return self.solver.function(params);
        }
        if let Constructor::Structure(i) = c
            && let Some((_, layout)) = d.attached.layout_by_id(i)
        {
            let mut out = VALUE;
            for index in (0..layout.arity).rev() {
                let arg = if layout.rows.get(index) == Some(&true) {
                    ROW
                } else {
                    VALUE
                };
                out = self.solver.arrow(arg, out);
            }
            return out;
        }
        let mut out = VALUE;
        for _ in 0..c.arity(d) {
            out = self.solver.arrow(VALUE, out);
        }
        out
    }

    fn check(&mut self, d: &Driver<'_>, scope: &mut Scope, ty: &Node, goal: Id) -> Check<()> {
        let mut head = if let Some(token) = tokens(ty).next()
            && token.kind() == K::SigilIdentifier
        {
            self.parameter(scope, token.text(), ty)
        } else if let Some(group) = ty
            .children()
            .find(|n| n.kind() == K::ParenthesizedTypeGroup)
        {
            let mut members = group
                .children()
                .filter(|n| n.kind() == K::TypeExpression)
                .peekable();
            match members.next() {
                Some(x)
                    if members.peek().is_none()
                        && !tokens(&group).any(|t| t.kind() == K::Comma) =>
                {
                    let id = self.solver.fresh(&x);
                    self.check(d, scope, &x, id)?;
                    id
                }
                first => {
                    for x in first.into_iter().chain(members) {
                        self.check(d, scope, &x, VALUE)?;
                    }
                    VALUE
                }
            }
        } else if let Some(template) = d.attached.aliases.applied_at(ty) {
            if arguments(ty).count() != template.params.len() {
                return Err(error(ty, Cause::Arity));
            }
            let params = self
                .aliases
                .get(&template.id())
                .ok_or_else(|| unsupported(ty))?;
            self.solver.function(params)
        } else if let Some(c) = Constructor::at(d, ty) {
            self.head(d, c)
        } else if d.reference_annotation_arguments(ty, false).is_some() {
            self.solver.function(&[ROW, VALUE])
        } else {
            // Unknown names, wildcards and associated names are resolved
            // by their owning checks, never equated with visible homonyms.
            self.solver.fresh(ty)
        };
        for child in ty.children() {
            match child.kind() {
                K::TypeApplyArgument => {
                    let arg = one(&child, K::TypeExpression)?;
                    let input = self.solver.fresh(&arg);
                    let output = self.solver.fresh(ty);
                    let function = self.solver.arrow(input, output);
                    self.solver.unify(function, head, ty)?;
                    self.check(d, scope, &arg, input)?;
                    head = output;
                }
                K::TypeArrowTail => {
                    self.solver.unify(VALUE, head, ty)?;
                    for t in child.children().filter(|n| n.kind() == K::TypeExpression) {
                        self.check(d, scope, &t, VALUE)?;
                    }
                    head = VALUE;
                }
                K::BracketRow => {
                    for x in child.children() {
                        if let Ok(name) = super::super::acts::variable(&x) {
                            let v = self.parameter(scope, &name, &x);
                            self.solver.unify(ROW, v, &x)?;
                        }
                        for arg in arguments(&x) {
                            self.check(d, scope, &arg, VALUE)?;
                        }
                    }
                }
                K::NamedRecordType => {
                    for field in child.children() {
                        if let Ok(t) = one(&field, K::TypeExpression) {
                            self.check(d, scope, &t, VALUE)?;
                        }
                    }
                }
                _ => (),
            }
        }
        self.solver.unify(goal, head, ty)
    }

    fn header(&mut self, d: &Driver<'_>, scope: &mut Scope, header: &Node) -> Check<()> {
        for ann in header
            .descendants()
            .filter(|n| n.kind() == K::PatternTypeAnnotation)
        {
            self.check(d, scope, &one(&ann, K::TypeExpression)?, VALUE)?;
        }
        Ok(())
    }
}

// An unsaturated name can be valid as a higher-kinded argument.
// Check the entire signature component in that case, never the
// nested argument as an independent value.
pub(super) fn check_application(d: &Driver<'_>, ty: &Node) -> Check<()> {
    if ty.descendants().any(|n| {
        n.kind() == K::TypeExpression
            && Constructor::at(d, &n).is_some_and(|c| {
                arguments(&n).count() != c.arity(d)
                    || d.attached
                        .kinds
                        .higher
                        .get(&c)
                        .is_some_and(|params| params.contains(&true))
            })
    }) {
        Context::reopen(d).check(d, &mut Scope::new(), ty, VALUE)?;
    }
    Ok(())
}

pub(super) fn install<I: Iterator<Item = Node>>(
    d: &mut Driver<'_>,
    items: impl Fn() -> I,
    record_sources: &[Node],
) -> Check<()> {
    let mut ctx = Context::default();
    let aliases = d.attached.aliases.clone();
    let available = !aliases.templates().is_empty();
    let mut applications = Vec::new();
    let mut bodies = Vec::new();
    let mut headers = Vec::new();
    for item in items() {
        let before = applications.len();
        if available && !super::super::aliases::declaration(&item) {
            applications.extend(
                item.descendants()
                    .filter(|v| v.kind() == K::TypeExpression && aliases.applied_at(v).is_some()),
            );
        }
        match item.kind() {
            K::StructDeclaration | K::TypeDeclaration | K::EnumDeclaration => {
                if applications.len() == before && !contains_application(&item.green()) {
                    continue;
                }
                let name = identifier(&item)?;
                let owner = if item.kind() == K::EnumDeclaration {
                    d.types_at(&item).owner(&name).map(Constructor::Enum)
                } else {
                    d.attached
                        .layouts
                        .get(&name)
                        .map(|l| Constructor::Structure(l.id))
                };
                let Some(owner) = owner else {
                    continue;
                };
                let mut vars = Scope::new();
                let params = item
                    .children()
                    .find(|n| n.kind() == K::DeclarationTypeParameterList)
                    .map(|list| {
                        tokens(&list)
                            .filter(|t| t.kind() == K::SigilIdentifier)
                            .map(|t| ctx.parameter(&mut vars, t.text(), &list))
                            .collect()
                    })
                    .unwrap_or_default();
                ctx.named.insert(owner, params);
                bodies.push((item, vars));
            }
            K::RoleDeclaration if contains_application(&item.green()) => headers.push(item),
            K::BindingStatement => {
                if let Some(header) = item.first_child()
                    && contains_application(&header.green())
                {
                    headers.push(header);
                }
            }
            _ => (),
        }
    }
    d.attached.kinds.active = available || !bodies.is_empty() || !headers.is_empty();
    // The alias table is in dependency order, including unused aliases.
    // Resolve at the declaration, before substituting caller arguments.
    for template in aliases.templates() {
        if ctx.aliases.contains_key(&template.id()) {
            continue;
        }
        let mut vars = Scope::new();
        let body = template.body();
        let params = template
            .params
            .iter()
            .map(|name| ctx.parameter(&mut vars, name, &body))
            .collect::<Vec<_>>();
        let term = ctx
            .check(d, &mut vars, &body, VALUE)
            .and_then(|()| Term::read(d, &body))
            .map_err(|e| d.locate(&body, e))?;
        ctx.aliases.insert(template.id(), params);
        d.attached.kinds.expansions.insert(template.id(), term);
    }
    for (item, mut vars) in bodies {
        for field in item
            .descendants()
            .filter(|n| matches!(n.kind(), K::StructField | K::EnumVariant))
        {
            for ty in field.children().filter(|n| n.kind() == K::TypeExpression) {
                ctx.check(d, &mut vars, &ty, VALUE)?;
            }
        }
    }
    for &id in ctx.aliases.values().chain(ctx.named.values()).flatten() {
        ctx.solver.complete(id);
    }
    let declarations = (!ctx.aliases.is_empty() || !ctx.named.is_empty()).then(|| {
        Box::new(Declarations {
            kinds: ctx.solver.snapshot(),
            named: ctx.named.clone(),
            aliases: ctx.aliases.clone(),
        })
    });
    d.attached.kinds.declarations = declarations;
    // A transparent product has no nominal head of its own. Its
    // field applications must still saturate the declared constructors,
    // including any higher-kinded arguments, before the first use.
    for record in record_sources {
        let ty = record
            .ancestors()
            .find(|n| n.kind() == K::TypeExpression)
            .ok_or_else(|| unsupported(record))?;
        // Resolve the product first, retaining its diagnostics for
        // an unknown name or a missing argument. Templates are now
        // available even under a field of an unused alias.
        effects::packet::Payload::check_alias(record, d)
            .and_then(|()| ctx.check(d, &mut Scope::new(), &ty, VALUE))
            .map_err(|e| match d.link {
                Some(link) => link.locate(record, e),
                None => e,
            })?;
    }
    for header in headers {
        ctx.header(d, &mut Scope::new(), &header)?;
    }
    // A nullary alternative need not witness any of the head arguments.
    // Check uses of higher nominal types even when a binding mentions
    // only concrete names (no applied type variable in the header).
    if ctx
        .named
        .values()
        .flatten()
        .any(|&id| ctx.solver.higher(id))
    {
        for item in items() {
            for header in item.descendants().filter(|n| n.kind() == K::BindingHeader) {
                if header.descendants().any(|n| {
                    n.kind() == K::TypeExpression
                        && Constructor::at(d, &n).is_some_and(|c| ctx.named.contains_key(&c))
                }) {
                    ctx.header(d, &mut Scope::new(), &header)?;
                }
            }
        }
    }
    for ty in applications {
        ctx.check(d, &mut Scope::new(), &ty, VALUE)?;
    }
    d.attached.kinds.higher = ctx
        .named
        .into_iter()
        .map(|(owner, params)| {
            (
                owner,
                params.into_iter().map(|id| ctx.solver.higher(id)).collect(),
            )
        })
        .collect();
    d.attached.kinds.descriptions = descriptions(d)?;
    // A first-order alias in a field brings the declaration into kind
    // checking. Once expanded it may require no constructor slots at
    // all. Its parent then uses ordinary signature generalization.
    let registry = &mut d.attached.kinds;
    registry.higher.retain(|head, flags| {
        !matches!(head, Constructor::Structure(_))
            || flags.contains(&true)
            || registry
                .descriptions
                .as_ref()
                .is_some_and(|m| m.contains_key(head))
    });
    Ok(())
}

// Resolve names and aliases once in the declaration scope. Reading
// and building the row graph must use the same field order.
fn descriptions(d: &Driver<'_>) -> Check<Descriptions> {
    let mut map = HashMap::new();
    for &c in d.attached.kinds.higher.keys() {
        let (shape, fields) = match c {
            Constructor::Enum(i) => {
                let Some(fields) = d.attached.kinds.enum_fields.get(&i) else {
                    continue;
                };
                (
                    fields[0].0.as_ref(),
                    fields
                        .iter()
                        .map(|(_, t)| Term::read(d, t))
                        .collect::<Check<Vec<_>>>()?,
                )
            }
            Constructor::Structure(i) => {
                let Some((name, _)) = d.attached.layout_by_id(i) else {
                    continue;
                };
                let Some(shape) = d.shapes.get(name.as_ref()) else {
                    continue;
                };
                (
                    shape.as_ref(),
                    shape
                        .constructor_fields(d)
                        .map(|t| Term::read(d, t))
                        .collect::<Check<Vec<_>>>()?,
                )
            }
            _ => continue,
        };
        if fields.is_empty() {
            continue;
        }
        let slots = shape.variables().map(|(n, i)| (n.clone(), i)).collect();
        map.insert(c, Arc::new(Parameters { slots, fields }));
    }
    Ok((!map.is_empty()).then(|| Arc::new(map)))
}

// One traversal can encounter shared ports or cycles through projections.
// Limit both total expansion and stack depth, including substituted fields.
pub(super) struct Budget<'a> {
    left: &'a mut usize,
    depth: usize,
}

impl<'a> Budget<'a> {
    pub(super) fn new(left: &'a mut usize) -> Self {
        Self { left, depth: 0 }
    }

    pub(super) fn descend(&mut self) -> Option<Budget<'_>> {
        if self.depth >= 96 {
            return None;
        }
        *self.left = self.left.checked_sub(1)?;
        Some(Budget {
            left: self.left,
            depth: self.depth + 1,
        })
    }
}

// The variables bound by the role are shared across member signatures.
// Implementation parameters, even if spelt the same, have their own scope.
pub(super) fn implementation(d: &Driver<'_>, role: &Node, head: &Node) -> Check<()> {
    let mut ctx = Context::reopen(d);
    let mut shared = Scope::new();
    let mut scope = Scope::new();
    let decl = role.first_child().ok_or_else(|| unsupported(role))?;
    let mut parameters = Vec::new();
    for arg in arguments(&decl) {
        let name = super::super::acts::variable(&arg)?;
        parameters.push(ctx.parameter(&mut shared, &name, &arg));
    }
    for stmt in super::super::acts::statements(&role.last_child().ok_or_else(|| unsupported(role))?)
    {
        ctx.header(d, &mut shared.clone(), &stmt)?;
    }
    for (ty, expected) in arguments(head).zip(parameters) {
        ctx.check(d, &mut scope, &ty, expected)?;
    }
    Ok(())
}
