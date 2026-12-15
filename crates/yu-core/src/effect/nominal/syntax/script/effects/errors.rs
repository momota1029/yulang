//! §5.7. An error constructor and its non-returning operation share an
//! identity. The generated helpers use the ordinary shallow handler path.
use super::super::super::{acts, declarations::parameters};
use super::{
    catalog::{Arm, Body, Signature},
    *,
};

mod display;
mod value;

#[derive(Clone, PartialEq, Eq, Hash)]
pub(in super::super) enum Tag {
    Symbol(String),
    Enum(crate::effect::nominal::Key),
    Ok(Option<String>),
    Err,
    Error(usize),
}

impl Tag {
    pub(in super::super) fn build(self, value: Data) -> Data {
        if matches!(value, Data::Never(_)) {
            return value;
        }
        Data::Symbol(self, Some(Rc::new(value)))
    }
}

#[derive(Default)]
pub(super) struct Errors {
    variants: HashMap<usize, Variant>,
    families: HashMap<String, Family>,
    links: Vec<usize>,
}

struct Variant {
    owner: String,
    label: String,
}

struct Family {
    direct: Vec<usize>,
    imports: Vec<(usize, usize)>,
}

pub(super) struct Route {
    via: Option<usize>,
    wrap: bool,
}

impl Catalog {
    pub(super) fn is_link(&self, id: usize) -> bool {
        matches!(self.ops[id].payload, Payload::From(..))
    }

    pub(in super::super) fn error_decl(
        &mut self,
        site: &Node,
        types: &declarations::Scope,
        base: usize,
    ) -> Check<()> {
        self.error_decl_in(site, types, base, identifier(site)?)
    }

    pub(in super::super) fn error_decl_in(
        &mut self,
        site: &Node,
        types: &declarations::Scope,
        base: usize,
        owner: String,
    ) -> Check<()> {
        let mut items = site.children().peekable();
        let params = items
            .next_if(|n| n.kind() == K::DeclarationTypeParameterList)
            .map(|n| parameters(&n))
            .transpose()?
            .unwrap_or_default();
        let parent = self.register(site, &owner, base, params.len())?;
        let mut entries = HashMap::new();
        let mut direct = Vec::new();
        for item in items {
            if item.kind() != K::EnumVariant {
                return Err(unsupported(&item));
            }
            let id = self.ops.len();
            let label = identifier(&item)?;
            if matches!(label.as_str(), "wrap" | "up")
                || entries.insert(label.clone(), id).is_some()
            {
                return Err(error(&item, Cause::Duplicate(label)));
            }
            let (payload, input) = Payload::read(&item, id, types, &params)?;
            if matches!(payload, Payload::From(..)) {
                self.errors.links.push(id);
            }
            self.errors.variants.insert(
                id,
                Variant {
                    owner: owner.clone(),
                    label,
                },
            );
            let mark = Mark {
                parent,
                op: direct.len() as u64,
                weight: Vec::new(),
            };
            self.ops.push(Signature {
                family: None,
                mark,
                input,
                payload,
                output: Ty::Never,
            });
            direct.push(id);
        }
        if direct.is_empty() {
            return Err(unsupported(site));
        }
        self.errors.families.insert(
            owner.clone(),
            Family {
                direct,
                imports: Vec::new(),
            },
        );
        self.members(parent, entries);
        Ok(())
    }

    // Resolve only direct from edges, after collecting all declarations.
    pub(in super::super) fn link_errors(&mut self) -> Check<()> {
        let mut seen = std::collections::HashSet::new();
        for &via in &self.errors.links {
            let v = &self.errors.variants[&via];
            let Payload::From(name, site) = &self.ops[via].payload else {
                unreachable!()
            };
            if !seen.insert((&v.owner, name)) {
                return Err(error(site, Cause::Ambiguous(name.clone())));
            }
            let source = self
                .errors
                .families
                .get(name)
                .ok_or_else(|| error(site, Cause::Unknown(name.clone())))?;
            let ids = source.direct.clone();
            let target = self.errors.families.get_mut(&v.owner).unwrap();
            target.imports.extend(ids.into_iter().map(|id| (id, via)));
        }
        Ok(())
    }

    pub(in super::super) fn error_parent(&self, name: &str) -> Option<u64> {
        let id = *self.errors.families.get(name)?.direct.first()?;
        Some(self.ops[id].mark.parent)
    }

    pub(in super::super) fn throws(&self, name: &str) -> Option<Vec<rows::Operation>> {
        let family = self.errors.families.get(name)?;
        Some(
            family
                .direct
                .iter()
                .map(|&id| {
                    let sig = &self.ops[id];
                    rows::Operation {
                        parent: sig.mark.parent,
                        op: sig.mark.op,
                        name: name.to_owned(),
                    }
                })
                .collect(),
        )
    }

    pub(in super::super) fn helper(&self, name: &str, method: &str) -> Option<Data> {
        let f = self.errors.families.get(name)?;
        let wrap = match method {
            "wrap" => true,
            "up" if !f.imports.is_empty() => false,
            _ => return None,
        };
        let mut operations = Vec::new();
        let mut add = |id, via| {
            let arm = Arm {
                pattern: None,
                guard: None,
                body: Body::Error(Route { via, wrap }),
            };
            operations.push((id, arm, "_".to_owned()));
        };
        for &(id, via) in &f.imports {
            add(id, Some(via));
        }
        if wrap {
            for &id in &f.direct {
                add(id, None);
            }
        }
        Some(Data::Handler(
            Rc::new(Template {
                argument_row: None,
                position: None,
                definition: None,
                ty: None,
                queue: None,
                parameters: Default::default(),
                result: None,
                values: Vec::new(),
                operations,
                wrap: wrap.then(|| name.to_owned()),
            }),
            None,
        ))
    }

    fn constructor(&self, id: usize, arg: Data) -> Data {
        if matches!(self.ops[id].payload, Payload::Empty) {
            Data::Symbol(Tag::Error(id), None)
        } else {
            Tag::Error(id).build(arg)
        }
    }
}

impl Driver<'_> {
    pub(super) fn route_error(
        &mut self,
        env: &Env,
        id: usize,
        route: &Route,
        payload: Data,
        site: &Node,
    ) -> Check<Data> {
        let mut value = self.effects.catalog.constructor(id, payload);
        if let Some(via) = route.via {
            if !route.wrap {
                return self.perform(env, via, value, site);
            }
            value = self.effects.catalog.constructor(via, value);
        }
        Ok(Tag::Err.build(value))
    }
}

impl Payload {
    fn read(
        item: &Node,
        id: usize,
        types: &declarations::Scope,
        params: &HashMap<String, usize>,
    ) -> Check<(Self, Ty)> {
        let fields: Vec<_> = item.children().collect();
        if tokens(item).any(|t| t.kind() == K::FromKw) {
            let ty = one(item, K::TypeExpression)?;
            if ty.first_child().is_some() {
                return Err(unsupported(&ty));
            }
            return Ok((Self::From(identifier(&ty)?, ty), Ty::Packet(id)));
        }
        if fields.first().is_some_and(|f| f.kind() == K::StructField) {
            return Ok((Self::record(fields, K::StructField, types)?, Ty::Packet(id)));
        }
        if fields.iter().any(|n| n.kind() != K::TypeExpression) {
            return Err(unsupported(item));
        }
        let tuple = match fields.as_slice() {
            [] => return Ok((Self::Empty, Ty::Unit)),
            [field] => {
                if let Ok(name) = acts::variable(field) {
                    let &pos = params.get(&name).ok_or_else(|| unsupported(field))?;
                    return Ok((Self::Single, Ty::Param(pos)));
                }
                if let Ok(group) = one(field, K::ParenthesizedTypeGroup)
                    && group.first_child().is_some()
                {
                    group.children().collect()
                } else {
                    return Ok((Self::Single, Self::plain(field, types)?));
                }
            }
            _ => fields,
        };
        Ok((Self::tuple(tuple, types)?, Ty::Packet(id)))
    }
}
