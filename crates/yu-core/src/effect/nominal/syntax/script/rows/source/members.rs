//! Expose solved ports at lexical declarations and dot selections.
//! Completion removes the selected edge only in the private editor check.
//! Each candidate is then checked with the ordinary dot resolver against
//! a fresh instance of the receiver. No candidate can constrain another.
use super::*;
use editor::{Member, Members, Selected};
use std::collections::BTreeSet;

#[derive(Clone, Default)]
pub(in super::super) struct Hovers {
    fields: Vec<((usize, usize), Id, Id, Field)>,
    bindings: Vec<((usize, usize), Id)>,
}

fn hovers(g: &mut Graph) -> Option<&mut Hovers> {
    let selections = g
        .selections
        .get_or_insert_with(|| Arc::new(Selection::Hover(Hovers::default())));
    match Arc::make_mut(selections) {
        Selection::Hover(hover) => Some(hover),
        _ => None,
    }
}

#[derive(Clone)]
pub(in super::super) enum Selection {
    Hover(Hovers),
    Argument {
        input: Id,
        position: Option<usize>,
        locals: Vec<Option<Id>>,
    },
    Complete {
        receiver: Id,
        action: Id,
    },
}

impl Driver<'_> {
    // The emitter can handle a preceding call with no open signature.
    // A fresh graph keeps its unknown result out of the compiler's plans.
    pub(super) fn probe_members(&self, root: &Node, position: Option<usize>) {
        let needed = match self.selections {
            Some(Members::Inspect { .. }) => root
                .descendants()
                .any(|n| matches!(n.kind(), K::FieldTail | K::IdentifierPattern)),
            Some(Members::Complete { field: site, .. } | Members::Argument { site, .. }) => {
                site.ancestors().any(|n| n == *root)
            }
            None => false,
        };
        if !needed {
            return;
        }
        self.probe(&Env::at(position), root, |src, now| {
            src.schedule.members_only = true;
            src.expr(root, now)
        });
    }
}

// Only the declaration owns the port. A later use may refer to a
// capture in another graph, or instantiate a local function at a new type.
pub(super) fn local(d: &Driver<'_>, g: &mut Graph, head: &Node, id: Id) {
    if let (Some(query @ Members::Inspect { .. }), Some(link)) = (d.selections, d.link)
        && let Some(site) = query.location(link, head)
        && let Some(hover) = hovers(g)
    {
        hover.bindings.push((site, id));
    }
}

pub(super) fn binding(d: &Driver<'_>, g: &mut Graph, pattern: &Node, env: &LexicalPorts) {
    if !matches!(d.selections, Some(Members::Inspect { .. })) {
        return;
    }
    for head in pattern
        .descendants()
        .filter(|n| n.kind() == K::IdentifierPattern)
    {
        if let Some(name) = tokens(&head).find(|t| t.kind() == K::Identifier)
            && let Some(&id) = env.get(name.text())
        {
            local(d, g, &head, id);
        }
    }
}

impl Source<'_, '_> {
    pub(super) fn argument_hole(&mut self, choices: &[String]) -> Id {
        let input = self.g.port();
        let locals = choices
            .iter()
            .map(|name| self.params.get(name).copied())
            .collect();
        self.g.selections = Some(Arc::new(Selection::Argument {
            input,
            position: self.position,
            locals,
        }));
        input
    }

    pub(super) fn observe_field(
        &mut self,
        query: &Members,
        field: &Node,
        key: Field,
        action: Id,
        value: Id,
        now: Id,
    ) -> Option<Id> {
        if let Members::Complete { field: target, .. } = query
            && target == field
        {
            self.g.selections = Some(Arc::new(Selection::Complete {
                receiver: value,
                action,
            }));
            return Some(self.g.port());
        }
        let result = self.read_field(field, key.clone(), action, value, now)?;
        if let Some(link) = self.d.link
            && let Some(site) = query.location(link, field)
            && let Some(hover) = hovers(self.g)
        {
            hover.fields.push((site, value, result, key));
        }
        Some(result)
    }
}

pub(super) fn observe(d: &Driver<'_>, g: &Graph, selection: &Selection) {
    match (d.selections, selection) {
        (
            Some(Members::Inspect {
                types,
                locals,
                observed,
                ..
            }),
            Selection::Hover(hover),
        ) => {
            observed.set(true);
            let ids = hover.bindings.iter().map(|&(_, id)| id).collect::<Vec<_>>();
            if !ids.is_empty()
                && let Some(values) = g.selection_types(&ids)
            {
                let mut locals = locals.borrow_mut();
                for (&(site, id), value) in hover.bindings.iter().zip(&values) {
                    // A capture-free function uses a placeholder port until
                    // it is called. Its scheme already has the full type.
                    let ty = match g.locals.get(&id) {
                        Some(local) if local.arguments.is_empty() => local.scheme.to_string(),
                        _ => display::local(value),
                    };
                    locals.insert(site, ty);
                }
            }
            let sites = &hover.fields;
            if sites.is_empty() {
                return;
            }
            let ports = sites
                .iter()
                .flat_map(|&(_, receiver, result, _)| [receiver, result])
                .collect::<Vec<_>>();
            let Some(selected) = g.selection_types(&ports) else {
                return;
            };
            let mut types = types.borrow_mut();
            for (&(site, receiver, _, ref key), pair) in sites.iter().zip(selected.chunks_exact(2))
            {
                // A field may itself contain a function. Classify the receiver's
                // member, independently of its result type or a following call.
                let field = matches!(&pair[0], Ty::Product(fields, _) if fields.contains_key(key))
                    || g.products
                        .get(&receiver)
                        .is_some_and(|fields| fields.contains_key(key))
                    || matches!(key, Field::Name(name) if
                        g.declared_owner(receiver).and_then(|owner| d.shapes.get(owner))
                            .is_some_and(|s| !s.positional && s.types.contains_key(name)));
                types.insert(
                    site,
                    Selected {
                        ty: display::selected(&pair[0], &pair[1]),
                        kind: if field { "property" } else { "method" },
                    },
                );
            }
        }
        (
            Some(Members::Complete {
                field,
                prefix,
                matches,
            }),
            &Selection::Complete { receiver, action },
        ) => {
            if let Some(shape) = g.selection_types(&[receiver]) {
                *matches.borrow_mut() = complete(d, g, field, receiver, action, prefix, &shape[0]);
            }
        }
        (
            Some(Members::Argument {
                site,
                choices,
                fitting,
            }),
            Selection::Argument {
                input,
                position,
                locals,
            },
        ) => {
            let Some(demand) = g.argument_demand(*input) else {
                return;
            };
            let ids = locals.iter().flatten().copied().collect::<Vec<_>>();
            let Some(types) = g.selection_types(&ids) else {
                return;
            };
            let mut types = types.iter();
            let mut fitting = fitting.borrow_mut();
            for (name, id) in choices.iter().zip(locals) {
                let local = id.and_then(|_| types.next());
                if let Some(detail) = fits(d, &demand, *position, site, name, local) {
                    fitting.insert(name.clone(), detail);
                }
            }
        }
        _ => (),
    }
}

fn fits(
    d: &Driver<'_>,
    demand: &Ty,
    position: Option<usize>,
    site: &Node,
    name: &str,
    local: Option<&Ty>,
) -> Option<String> {
    let mut g = Graph::with_casts(d, site);
    let value = if let Some(ty) = local {
        Instance::default().open(&mut g, ty, true)
    } else {
        let (value, key) = d.global_entry(position, name, site).ok()??;
        if let Some(scheme) = d.stored.original(key.unwrap_or(name), value) {
            scheme.instantiate(&mut g)
        } else {
            g.constant(value)?
        }
    };
    if g.unconstrained(value) {
        return None;
    }
    let target = Instance::default().open(&mut g, demand, false);
    g.flow(value, target);
    if !g.solve()? || g.selection_error.is_some() {
        return None;
    }
    Some(g.generalize(value)?.to_string())
}

fn complete(
    d: &Driver<'_>,
    g: &Graph,
    site: &Node,
    receiver: Id,
    action: Id,
    prefix: &str,
    shape: &Ty,
) -> Vec<Member> {
    if g.unconstrained(receiver) {
        return Vec::new();
    }
    let mut names = BTreeSet::new();
    let mut fields = BTreeSet::new();
    if let Some(product) = g.products.get(&receiver) {
        for key in product.keys() {
            if let Field::Name(name) = key
                && !g.optional.get(&receiver).is_some_and(|ks| ks.contains(key))
            {
                fields.insert(name.as_str());
            }
        }
    }
    let owner = g.declared_owner(receiver);
    if let Some(name) = owner
        && d.bundled.visible(name, site)
        && let Some(shape) = d.shapes.get(name)
        && !shape.positional
    {
        fields.extend(shape.types.keys().map(String::as_str));
    }
    names.extend(fields.iter().copied());
    if let Some(methods) = d
        .interfaces
        .as_ref()
        .and_then(|all| g.companion(receiver, all))
    {
        names.extend(methods.methods.keys().map(String::as_str));
    }
    for ((ty, name), method) in d.methods.iter() {
        if (ty.is_empty() || Some(ty.as_str()) == owner) && d.method_visible(ty, method, site) {
            names.insert(name.as_str());
        }
    }
    names.extend(d.attached.method_names(site));
    names.extend(
        d.lib
            .fold_defaults()
            .filter(|n| d.fold_default(n, site).is_some()),
    );
    names.extend(
        d.effects
            .catalog
            .method_names()
            .filter(|name| d.effects.catalog.has_method_at(name, site)),
    );
    if d.attached.fold_method("fold", site) {
        names.insert("fold");
    }
    if d.attached.index_method("index", site) {
        names.insert("index");
    }
    names.extend(
        ["add", "sub", "mul", "div", "eq"]
            .into_iter()
            .filter(|n| d.attached.arithmetic(n, site).is_some()),
    );
    names.insert("show");
    if d.lib.standard_entry {
        names.insert("debug");
    }
    if g.is_reference(receiver) {
        names.extend(["get", "run", "update"]);
    }
    if g.error_owner(receiver).is_some() {
        names.insert("throw");
    }
    names
        .into_iter()
        .filter(|name| name.starts_with(prefix) && yu_syntax::is_yumark_identifier(name))
        .filter_map(|name| {
            let ty = check(d, site, shape, g.visible(action), name)?;
            Some(Member {
                name: name.into(),
                ty,
                field: fields.contains(name),
            })
        })
        .collect()
}

// The method body may return a narrower type than the public role.
// Resolve its signature on the implementation receiver just as at a use.
pub(super) fn implementation(d: &Driver<'_>, g: &Graph, body: &Node, receiver: Id) {
    if let Some(
        query @ Members::Inspect {
            types, observed, ..
        },
    ) = d.selections
        && let Some(link) = d.link
        && let Some(pattern) = Members::member_pattern(body)
        && let Some(site) = query.location(link, &pattern)
        && let Ok(name) = identifier(&pattern)
        && let Some(ty) = g.selection_types(&[receiver])
        && let Some(detail) = check(d, &pattern, &ty[0], &[], &name)
    {
        observed.set(true);
        types.borrow_mut().insert(
            site,
            Selected {
                ty: detail,
                kind: "method",
            },
        );
    }
}

fn check(
    d: &Driver<'_>,
    site: &Node,
    shape: &Ty,
    operations: &[Operation],
    name: &str,
) -> Option<String> {
    let mut g = Graph::with_casts(d, site);
    let value = Instance::default().open(&mut g, shape, true);
    g.instantiated(value);
    let action = g.row();
    for op in operations {
        g.emit(op.clone(), action);
    }
    let result = g.port();
    let dot = handler::Dot {
        node: site.clone(),
        key: Field::Name(name.into()),
        index: None,
        in_arm: false,
        owner: 0,
        site: (0, site.text_range().start().into()),
        action,
        value,
        now: g.row(),
        result,
    };
    let mut schedule = Schedule::default();
    let ok = handler::resolve(d, &HashMap::new(), &mut g, vec![dot], &mut schedule)?;
    if !ok || schedule.invalid.is_some() || g.selection_error.is_some() {
        return None;
    }
    // The argument of a two-input role is still open here, but an
    // associated output required on a known receiver must already exist.
    if let Some(owner) = g.declared_owner(value)
        && g.elements.iter().any(|(source, key, _)| {
            *source == value
                && key
                    .as_ref()
                    .and_then(|k| k.declaration.as_ref())
                    .is_some_and(|role| !d.attached.supports_projection(role, owner, site))
        })
    {
        return None;
    }
    if g.displays
        .iter()
        .any(|&(id, mode)| mode == Formatting::Display && handler::missing_display(d, &g, id))
    {
        return None;
    }
    if site.kind() == K::PatternFieldTail {
        let pair = g.selection_types(&[value, result])?;
        return Some(display::selected(&pair[0], &pair[1]));
    }
    Some(g.generalize(result)?.to_string())
}
