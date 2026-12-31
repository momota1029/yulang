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

#[derive(Clone, Default)]
pub(super) struct Errors {
    variants: HashMap<usize, Variant>,
    // By the name that identifies the family: the path in a child
    // module. A written name first goes through the effect names.
    families: HashMap<String, Family>,
    owners: HashMap<u64, String>,
    links: Vec<usize>,
}

#[derive(Clone)]
struct Variant {
    owner: String,
    // Shown before the label. A declaration of a child module shows its own
    // name, like the constructors of an enum.
    name: String,
    label: String,
}

#[derive(Clone)]
struct Family {
    parent: u64,
    arity: usize,
    direct: Vec<usize>,
    imports: Vec<(usize, usize)>,
}

pub(in super::super) struct ErrorHandler<'a> {
    pub wrap: Option<&'a str>,
    pub direct: &'a [usize],
    pub imports: &'a [(usize, usize)],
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
        owner: String,
        // The key in a child module.
        key: Option<String>,
    ) -> Check<()> {
        let mut items = site.children().peekable();
        let params = items
            .next_if(|n| n.kind() == K::DeclarationTypeParameterList)
            .map(|n| parameters(&n))
            .transpose()?
            .unwrap_or_default();
        let (parent, name) = match key {
            Some(key) => (
                self.register_child(site, key, &owner, base, params.len())?,
                identifier(site)?,
            ),
            None => (
                self.register(site, &owner, base, params.len())?,
                owner.clone(),
            ),
        };
        let mut entries = HashMap::new();
        let mut direct = Vec::new();
        for item in items.filter(|n| n.kind() != K::DerivesClause) {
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
                    name: name.clone(),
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
        self.errors.owners.insert(parent, owner.clone());
        self.errors.families.insert(
            owner,
            Family {
                parent,
                arity: params.len(),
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
        for via in self.errors.links.clone() {
            let Payload::From(name, site) = &self.ops[via].payload else {
                unreachable!()
            };
            let (name, site) = (name.clone(), site.clone());
            let Some(source) = self.error_family(&name, &site).map(str::to_owned) else {
                return Err(self.unknown_family(name, &site));
            };
            let owner = self.errors.variants[&via].owner.clone();
            if !seen.insert((owner.clone(), source.clone())) {
                return Err(error(&site, Cause::Ambiguous(name)));
            }
            let ids = self.errors.families[&source].direct.clone();
            let target = self.errors.families.get_mut(&owner).unwrap();
            target.imports.extend(ids.into_iter().map(|id| (id, via)));
            // The payload now holds the identity, not the spelling.
            self.ops[via].payload = Payload::From(source, site);
        }
        Ok(())
    }

    /// The error that a written name denotes.
    pub(in super::super) fn error_family(&self, name: &str, site: &Node) -> Option<&str> {
        let (parent, _) = self.family(name, site)?;
        Some(self.errors.owners.get(&parent)?)
    }

    /// The identity and the number of parameters of an error.
    pub(in super::super) fn error_head(&self, owner: &str) -> Option<(u64, usize)> {
        let family = self.errors.families.get(owner)?;
        Some((family.parent, family.arity))
    }

    pub(in super::super) fn error_variant(&self, owner: &str, label: &str) -> Option<usize> {
        let family = self.errors.families.get(owner)?;
        let mut ids = family.direct.iter().copied();
        ids.find(|id| self.errors.variants[id].label == label)
    }

    pub(in super::super) fn error_names(&self, links: &[(usize, usize)]) -> Vec<(String, String)> {
        let name = |i| {
            let variant = &self.errors.variants[&i];
            format!("{}::{}", variant.owner, variant.label)
        };
        links.iter().map(|&(x, y)| (name(x), name(y))).collect()
    }

    pub(in super::super) fn error_tag(&self, id: usize) -> (u64, usize, usize) {
        let mark = &self.ops[id].mark;
        let family = &self.errors.families[self.error_owner(id)];
        (mark.parent, mark.op as usize, family.direct.len())
    }

    pub(in super::super) fn error_parent(&self, name: &str) -> Option<u64> {
        Some(self.errors.families.get(name)?.parent)
    }

    pub(in super::super) fn throws(&self, name: &str) -> Option<Vec<rows::Operation>> {
        let family = self.errors.families.get(name)?;
        Some(family.direct.iter().map(|&id| self.error_op(id)).collect())
    }

    pub(in super::super) fn helper(&self, name: &str, method: &str, site: &Node) -> Option<Data> {
        Some(Data::Handler(
            self.error_handler(name, method, site)?.template(),
            None,
        ))
    }

    pub(in super::super) fn error_op(&self, id: usize) -> rows::Operation {
        let sig = &self.ops[id];
        rows::Operation {
            parent: sig.mark.parent,
            op: sig.mark.op,
            name: self.error_owner(id).into(),
        }
    }

    // A direct import defines one candidate for each operation of the
    // source family. Never resolve competing targets by declaration order.
    pub(in super::super) fn error_lifts(
        &self,
        allowed: &crate::effect::call::Permission,
    ) -> Vec<(usize, usize)> {
        let mut candidates = HashMap::new();
        for family in self.errors.families.values() {
            for &(source, target) in &family.imports {
                if allowed.allows(self.ops[target].mark.parent)
                    && !allowed.allows(self.ops[source].mark.parent)
                {
                    candidates
                        .entry(source)
                        .and_modify(|via| *via = None)
                        .or_insert(Some(target));
                }
            }
        }
        let mut lifted: Vec<_> = candidates
            .into_iter()
            .filter_map(|(source, via)| Some((source, via?)))
            .collect();
        lifted.sort_unstable();
        lifted
    }

    pub(in super::super) fn error_handler<'a>(
        &'a self,
        name: &str,
        method: &str,
        site: &Node,
    ) -> Option<ErrorHandler<'a>> {
        let name = self.error_family(name, site)?;
        let f = self.errors.families.get(name)?;
        let wrap = match method {
            "wrap" => true,
            "up" if !f.imports.is_empty() => false,
            _ => return None,
        };
        Some(ErrorHandler {
            wrap: wrap.then_some(name),
            direct: if wrap { &f.direct } else { &[] },
            imports: &f.imports,
        })
    }
}

impl ErrorHandler<'_> {
    pub(in super::super) fn template(&self) -> Rc<Template> {
        let wrap = self.wrap.is_some();
        let mut operations = Vec::new();
        let mut add = |id, via| {
            let arm = Arm {
                pattern: None,
                guard: None,
                body: Body::Error(Route { via, wrap }),
            };
            operations.push((id, arm, "_".to_owned()));
        };
        for &(id, via) in self.imports {
            add(id, Some(via));
        }
        for &id in self.direct {
            add(id, None);
        }
        Rc::new(Template {
            argument_row: None,
            position: None,
            definition: None,
            ty: None,
            queue: None,
            parameters: Default::default(),
            result: None,
            arms: Rc::new(catalog::Arms {
                values: Vec::new(),
                operations,
            }),
            wrap: self.wrap.map(str::to_owned),
        })
    }
}

impl Catalog {
    pub(super) fn constructor(&self, id: usize, arg: Data) -> Data {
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
            let (name, 0) = Catalog::row_name(&ty)? else {
                return Err(unsupported(&ty));
            };
            return Ok((Self::From(name, ty), Ty::Packet(id)));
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
