//! §7.1. Keep the resolved declaration order. Inspection and execution
//! share the same schemes, including after the module closes weak ports.
use super::super::binders;
use super::*;

pub(super) enum Export {
    Global(String),
    Method(Rc<bindings::Definition>),
}

impl Driver<'_> {
    // §2.5, §4.6. Keep source order and verify private members too. A
    // method without an inferred body cannot supply a public signature.
    pub(super) fn export_companion(
        &self,
        owner: &str,
        item: &Node,
        exports: &mut Vec<(String, Export)>,
    ) -> Check<()> {
        let mut members: Vec<_> = self
            .methods
            .iter()
            .filter(|((ty, _), _)| *ty == owner)
            .collect();
        members.sort_by_key(|(_, f)| f.body.text_range().start());
        for ((_, name), f) in members {
            if f.inferred.get().is_none() {
                return Err(unsupported(&f.body));
            }
            if f.receiver.as_ref().is_some_and(|_| f.visible_at(item)) {
                let key = format!("{owner}.{name}");
                exports.push((key, Export::Method(f.clone())));
            }
        }
        Ok(())
    }
}

pub type Types = Vec<(String, Option<String>)>;

impl Data {
    // A named handler has an ordinary source declaration even though
    // the emitter needs the template for its unevaluated argument.
    pub(super) fn row_definition(&self) -> Option<&Rc<bindings::Definition>> {
        match self {
            Data::Function(f) => Some(f),
            Data::Handler(spec, None) => spec.definition.as_ref(),
            _ => None,
        }
    }
}

pub(in super::super) fn public_name(
    item: &Node,
    name: &str,
    at: Option<super::super::modules::At<'_>>,
) -> Option<String> {
    if name == "_" || !public(item) {
        return None;
    }
    match at {
        Some(at) => at.public_name(name),
        None => Some(name.to_owned()),
    }
}

pub(in super::super) fn public(item: &Node) -> bool {
    item.kind() == K::BindingStatement
        && item.first_child().is_some_and(|header| {
            matches!(
                tokens(&header).next().map(|t| t.kind()),
                Some(K::PubKw | K::OurKw)
            )
        })
}

pub(super) fn snapshot(item: &Node, env: &Env, public: &mut Vec<(String, Data)>) {
    let Some(pattern) = item.first_child().and_then(|h| h.first_child()) else {
        return;
    };
    let Ok(bound) = binders::names(&pattern) else {
        return;
    };
    let mut keys = bound.into_iter().collect::<Vec<_>>();
    keys.sort_unstable();
    for name in keys {
        if let Some(value) = env.get(&name) {
            public.push((name, value.clone()));
        }
    }
}

pub(super) type Public = Vec<(String, Option<Arc<Scheme>>)>;

pub(super) fn finish(
    public: Public,
    stored: &rows::Store,
    mut report: Option<&mut Types>,
) -> Vec<(String, Arc<Scheme>)> {
    let mut inferred = Vec::with_capacity(public.len());
    for (name, slot) in public {
        let scheme = slot.and_then(|s| stored.public(s));
        if let Some(types) = report.as_deref_mut() {
            types.push((name.clone(), scheme.as_ref().map(ToString::to_string)));
        }
        if let Some(s) = scheme {
            inferred.push((name, s));
        }
    }
    inferred
}
