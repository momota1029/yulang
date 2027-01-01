//! §7.1. Keep the resolved declaration order. Inspection and execution
//! share the same schemes, including after the module closes weak ports.
use super::super::{binders, modules};
use super::*;

pub(super) enum Export<'a> {
    Global(std::borrow::Cow<'a, str>),
    Deferred(usize),
    Method(Rc<bindings::Definition>),
}

impl Driver<'_> {
    // §2.5, §4.6. Keep source order and verify private members too. A
    // method without an inferred body cannot supply a public signature.
    pub(super) fn export_companion(
        &self,
        owner: &str,
        item: &Node,
        exports: &mut Vec<(String, Export<'_>)>,
    ) -> Check<()> {
        let mut members: Vec<_> = self
            .methods
            .iter()
            .filter(|((ty, _), _)| *ty == owner)
            .collect();
        members.sort_by_key(|(_, f)| f.body.text_range().start());
        for ((_, name), f) in members {
            if f.inferred.get().is_none() {
                if self.sleeping.contains_key(&Rc::as_ptr(f)) {
                    // Verify the complete companion on the check-only pass.
                    if let Some(run) = self.entry.and_then(|e| e.run) {
                        run.remaining.set(true);
                    }
                    continue;
                }
                return Err(unsupported(&f.body));
            }
            if f.receiver
                .as_ref()
                .is_some_and(|_| f.visible_at(item, &self.attached.bands))
            {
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

pub(super) fn public_name(
    visible: bool,
    name: impl AsRef<str> + Into<String>,
    at: modules::At<'_>,
) -> Option<String> {
    if !visible || name.as_ref() == "_" {
        return None;
    }
    if at.link.flat {
        Some(name.into())
    } else {
        at.public_name(name.as_ref())
    }
}

pub(in super::super) fn public(item: &Node) -> bool {
    item.kind() == K::BindingStatement
        && modules::binding_header(&item.green()).is_some_and(binders::published)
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

type Entries = Vec<(String, Arc<Scheme>)>;

// The display report owns the declaration strings. A deferred edit also
// returns a Script, whose slice API needs a second independent set of
// strings only on first access. Keep its names together until then.
#[derive(Default)]
pub(super) struct Signatures {
    ready: std::cell::OnceCell<Entries>,
    packed: std::cell::Cell<Option<Box<Packed>>>,
}

struct Packed {
    names: String,
    ends: Vec<(usize, Arc<Scheme>)>,
}

impl Signatures {
    pub(super) fn entries(&self) -> &[(String, Arc<Scheme>)] {
        self.ready.get_or_init(|| {
            let Some(packed) = self.packed.take() else {
                return Vec::new();
            };
            let Packed { names, ends } = *packed;
            let mut start = 0;
            ends.into_iter()
                .map(|(end, scheme)| {
                    let name = names[start..end].to_owned();
                    start = end;
                    (name, scheme)
                })
                .collect()
        })
    }

    #[cfg(test)]
    pub(super) fn ready(&self) -> bool {
        self.ready.get().is_some()
    }
}

pub(super) fn finish(
    public: Public,
    stored: &rows::Store,
    mut report: Option<&mut Types>,
    deferred: bool,
) -> Signatures {
    if let Some(types) = report.as_deref_mut() {
        types.reserve(public.len());
        if deferred && !public.is_empty() {
            let mut packed = Packed {
                names: String::with_capacity(public.iter().map(|(name, _)| name.len()).sum()),
                ends: Vec::with_capacity(public.len()),
            };
            for (name, slot) in public {
                let scheme = slot.and_then(|s| stored.public(s));
                let text = render(&scheme, packed.ends.last(), types);
                if let Some(s) = scheme {
                    packed.names.push_str(&name);
                    packed.ends.push((packed.names.len(), s));
                }
                types.push((name, text));
            }
            return Signatures {
                packed: std::cell::Cell::new(Some(Box::new(packed))),
                ..Default::default()
            };
        }
    }
    let mut inferred = Vec::with_capacity(public.len());
    for (name, slot) in public {
        let scheme = slot.and_then(|s| stored.public(s));
        if let Some(types) = report.as_deref_mut() {
            types.push((name.clone(), render(&scheme, inferred.last(), types)));
        }
        if let Some(s) = scheme {
            inferred.push((name, s));
        }
    }
    Signatures {
        ready: std::cell::OnceCell::from(inferred),
        ..Default::default()
    }
}

// Adjacent exports often have the same interned scheme. Compare the
// final public interfaces while both are still live.
fn render<K>(
    scheme: &Option<Arc<Scheme>>,
    previous: Option<&(K, Arc<Scheme>)>,
    types: &Types,
) -> Option<String> {
    let scheme = scheme.as_ref()?;
    if let Some((_, prev)) = previous
        && Arc::ptr_eq(prev, scheme)
        && let Some((_, Some(rendered))) = types.last()
    {
        return Some(rendered.clone());
    }
    Some(scheme.to_string())
}
