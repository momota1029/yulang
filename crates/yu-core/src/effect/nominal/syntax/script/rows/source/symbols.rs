//! §4.5. A value offering tags S can go to a reader covering T iff
//! S ⊆ T, with covariant payloads. Represent its interface in the
//! graph as ({label: payload -> (), ...} -> ()) under a private head.
//! Record width is reversed once, payload flow twice. No function or
//! record is constructed at runtime and neither arrow carries effects.
use super::super::super::symbols as written;
use super::*;

fn head() -> Head {
    Head {
        owner: Nominal::Symbols,
        name: "variant".into(),
        layout: None,
    }
}

fn route(g: &mut Graph, tags: Product<Id>, provided: bool) -> Id {
    let table = g.port();
    let fields = tags
        .into_iter()
        .map(|(name, payload)| {
            let unit = g.literal(Bound::UNIT);
            let pure = g.row();
            (name, g.arrow(payload, unit, pure))
        })
        .collect();
    g.product(table, fields, !provided);
    let unit = g.literal(Bound::UNIT);
    let pure = g.row();
    g.arrow(table, unit, pure)
}

pub(super) fn reader(g: &mut Graph, fields: Product<Id>) -> Id {
    let consumer = route(g, fields, false);
    g.variant(head(), consumer, false)
}

pub(super) fn offered(g: &mut Graph, fields: Product<Id>) -> Id {
    let consumer = route(g, fields, true);
    g.variant(head(), consumer, true)
}

// Keep the enclosing parameter scope across alternatives, nested tags
// and containers. An occurrence of 'a denotes the same port throughout.
fn payload_port(
    d: &Driver<'_>,
    g: &mut Graph,
    ty: &Node,
    vars: &mut HashMap<String, Id>,
    input: bool,
) -> Option<Id> {
    if let Some(key) = syntax::parameter_variable(ty) {
        return Some(*vars.entry(key).or_insert_with(|| g.port()));
    }
    if ty
        .last_child()
        .is_some_and(|n| n.kind() == K::TypeArrowTail)
    {
        if input {
            let id = g.port();
            annotate_parameter(d, g, id, ty, vars)?.ok()?;
            return Some(id);
        }
        return stored_arrow_port(d, g, ty, d.stored_arrow(ty)?.ok()?);
    }
    let id = g.port();
    if let Some(nested) = written::annotation(ty) {
        annotate(d, g, id, &nested, vars, input)?;
    } else if let Some((path, key)) = d.open_collection(ty) {
        let leaf = match key {
            Some(key) => *vars.entry(key).or_insert_with(|| g.port()),
            None => g.port(),
        };
        data_fields::bind_collection(d, g, id, &path, leaf, input)?;
    } else {
        annotate_scoped(d, g, id, ty, ValueSite::Ordinary(input), vars)?;
    }
    Some(id)
}

pub(super) fn annotate(
    d: &Driver<'_>,
    g: &mut Graph,
    id: Id,
    tags: &Node,
    vars: &mut HashMap<String, Id>,
    input: bool,
) -> Option<()> {
    let mut fields = Product::new();
    for tag in tags.children() {
        let name = identifier(&tag).ok()?;
        let value = match written::payload(&tag).ok()? {
            None => {
                let unit = g.port();
                g.annotate(unit, Bound::UNIT);
                unit
            }
            Some(ty) => payload_port(d, g, &ty, vars, input)?,
        };
        if fields.insert(Field::Name(name), value).is_some() {
            return None;
        }
    }
    // A written row also supplies every declared tag. Thus a
    // forwarded parameter exports the complete closed annotation.
    let supplied = offered(g, fields.clone());
    let consumer = route(g, fields, false);
    g.annotate_variant(id, head(), consumer);
    g.flow(supplied, id);
    Some(())
}

impl Source<'_, '_> {
    pub(super) fn construct_symbol(&mut self, name: &Node, rest: &[Node], now: Id) -> Option<Id> {
        let applied = rest.first().is_some_and(|arg| {
            matches!(
                arg.kind(),
                K::CallTail | K::MlArgument | K::ColonApplicationTail
            )
        });
        let payload = if applied {
            self.g.port()
        } else {
            self.g.literal(Bound::UNIT)
        };
        let fields = [(Field::Name(identifier(name).ok()?), payload)].into();
        let value = offered(self.g, fields);
        // The first argument constructs the tag. Further arguments apply
        // to the resulting value, even within the same C-style call.
        let head = if applied {
            let pure = self.g.row();
            self.g.arrow(payload, value, pure)
        } else {
            value
        };
        self.arguments(head, rest.iter().cloned(), now)
    }
}
