//! An optional view of already checked declarations. A projection always
//! refers to the binding at its declaration, before subsequent shadowing.
//! Open schemes retain correlations before specialization. For declarations
//! outside this fragment, report only what the closed compiler retained.
use super::super::{binders, branch::recursion::Library};
use super::*;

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

pub(in super::super) enum Projection {
    Scalar(Base),
    Slot(usize),
    Function(usize),
    Consumer(Arc<crate::recursive::branch::cases::Plan>),
    Open(Arc<Scheme>),
    Tuple(Vec<Projection>),
    Record(Vec<(String, Projection)>),
    Unknown,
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

pub(super) fn project(public: Vec<(String, Data)>, library: &Library) -> Vec<(String, Projection)> {
    public
        .into_iter()
        .map(|(name, value)| {
            let p = match &value {
                _ if let Some(s) = value.row_definition().and_then(|f| f.inferred.get()) => {
                    Projection::Open(s.clone())
                }
                Data::Function(f) => library
                    .entry(&name, &f.body)
                    .map_or(Projection::Unknown, Projection::Function),
                _ => Projection::value(&value, &mut 4096),
            };
            (name, p)
        })
        .collect()
}

impl Projection {
    // The first-order path already solved these declarations. Project
    // the same payload bounds without revisiting the syntax or using
    // any of the particular calls which specialized the image.
    pub(in super::super) fn open_nominal(
        &mut self,
        types: &super::super::declarations::Scope,
        code: &Program,
    ) {
        let Some(scheme) = Scheme::nominal(self, types, code) else {
            return;
        };
        *self = Self::Open(Arc::new(scheme));
    }

    fn value(v: &Data, remaining: &mut usize) -> Self {
        // A shared product can describe exponentially many displayed leaves.
        if *remaining == 0 {
            return Self::Unknown;
        }
        *remaining -= 1;
        match v {
            Data::Scalar(b, _) => Self::Scalar(*b),
            Data::Inferred(Expr::Read(i)) => Self::Slot(*i),
            Data::Tuple(items) if items.len() <= *remaining => {
                Self::Tuple(items.iter().map(|x| Self::value(x, remaining)).collect())
            }
            Data::Record(None, items) if items.len() <= *remaining => {
                let mut fields: Vec<_> = items.iter().collect();
                fields.sort_unstable_by_key(|(key, _)| *key);
                Self::Record(
                    fields
                        .into_iter()
                        .map(|(key, v)| (key.clone(), Self::value(v, remaining)))
                        .collect(),
                )
            }
            Data::Restricted(_, x) => Self::value(x, remaining),
            _ => Self::Unknown,
        }
    }

    fn render(&self, code: &Program) -> Option<String> {
        match self {
            Self::Unknown | Self::Consumer(_) => None,
            Self::Open(s) => Some(s.to_string()),
            Self::Scalar(b) => Some(b.name().to_owned()),
            Self::Slot(i) => code.image().initializer_type(i.checked_sub(1)?),
            Self::Tuple(xs) => {
                let types = xs
                    .iter()
                    .map(|x| x.render(code))
                    .collect::<Option<Vec<_>>>()?;
                let comma = if types.len() == 1 { "," } else { "" };
                Some(format!("({}{comma})", types.join(", ")))
            }
            Self::Record(fields) => {
                let items = fields
                    .iter()
                    .map(|(k, x)| Some(format!("{k}: {}", x.render(code)?)))
                    .collect::<Option<Vec<_>>>()?;
                Some(format!("{{{}}}", items.join(", ")))
            }
            Self::Function(i) => {
                let s = code.signature(*i)?;
                let param = match (s.forwards, s.upper == Union::ALL) {
                    (true, true) => "'a".into(),
                    (true, false) => format!("('a & {})", s.upper),
                    (false, true) => "any".into(),
                    (false, false) => s.upper.to_string(),
                };
                let result = if !s.forwards {
                    s.lower.to_string()
                } else if s.lower == Union::NEVER {
                    "'a".into()
                } else {
                    format!("('a | {})", s.lower)
                };
                Some(format!("{param} -> {result}"))
            }
        }
    }
}

pub(in super::super) fn finish(
    report: &mut Types,
    exports: Vec<(String, Projection)>,
    code: &Program,
) {
    report.extend(exports.into_iter().map(|(name, p)| (name, p.render(code))));
}
