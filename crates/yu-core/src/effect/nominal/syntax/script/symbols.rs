//! §4.5. Both written forms share one PolymorphicVariantType. Its
//! children give the spelling and optional payload of each alternative.
use super::*;

pub(super) fn annotation(ty: &Node) -> Option<Node> {
    let mut children = ty.children().filter(|n| n.kind() != K::BracketRow);
    let tags = children.next()?;
    (tags.kind() == K::PolymorphicVariantType && children.next().is_none()).then_some(tags)
}

pub(super) fn payload(tag: &Node) -> Check<Option<Node>> {
    let Some(arg) = tag.first_child() else {
        return Ok(None);
    };
    let ty = one(&arg, K::TypeExpression)?;
    Ok(Some(
        product::transparent_type_group(&ty, false).unwrap_or(ty),
    ))
}

#[derive(Clone)]
pub(super) enum Parameter {
    Value(Node),
    Product(Node),
    List { ty: Node, tags: Node },
}

impl Parameter {
    pub(super) fn read(
        lib: &Prelude,
        link: Option<&super::super::modules::Link>,
        ty: &Node,
    ) -> Option<Self> {
        let inner = product::transparent_type_group(ty, false);
        let ty = inner.as_ref().unwrap_or(ty);
        let has_arrow = |tags: &Node| tags.descendants().any(|n| n.kind() == K::TypeArrowTail);
        if let Some(tags) = annotation(ty) {
            return has_arrow(&tags).then_some(Parameter::Value(tags));
        }
        if let Ok(group) = single(ty)
            && matches!(group.kind(), K::NamedRecordType | K::ParenthesizedTypeGroup)
        {
            return group
                .descendants()
                .any(|node| node.kind() == K::PolymorphicVariantType && has_arrow(&node))
                .then_some(Parameter::Product(group));
        }
        let arg = lists::list_argument(lib, link, ty, false)?;
        let item = lists::ungroup_element(one(&arg, K::TypeExpression).ok()?).ok()?;
        let tags = annotation(&item)?;
        has_arrow(&tags).then(|| Parameter::List {
            ty: ty.clone(),
            tags,
        })
    }

    pub(super) fn root(&self) -> &Node {
        match self {
            Self::Product(group) => group,
            Self::Value(tags) | Self::List { tags, .. } => tags,
        }
    }
}

impl Driver<'_> {
    pub(super) fn bind_tagged_parameter(
        &mut self,
        parameter: Parameter,
        arg: Data,
        site: &Node,
        origin: &Env,
    ) -> Check<Data> {
        if matches!(arg, Data::Never(_)) {
            return Ok(arg);
        }
        match parameter {
            Parameter::Value(tags) => self.symbol_argument(arg, &tags, site, Some(origin)),
            Parameter::Product(group) => {
                let product =
                    effects::packet::Payload::annotated_product(&group, self.types_at(&group))?;
                product.view(self, arg, site, Some(origin))
            }
            Parameter::List { ty, tags } => {
                let arg = self.list_input(arg);
                self.arrays.annotation(&arg, &ty, site, false);
                self.demand_symbol_list(arg, &tags, site, Some(origin))
            }
        }
    }

    pub(super) fn expect_symbol(&mut self, value: Data, tags: &Node, site: &Node) -> Check<Data> {
        self.symbol_argument(value, tags, site, None)
    }

    pub(super) fn symbol_argument(
        &mut self,
        value: Data,
        tags: &Node,
        site: &Node,
        caller: Option<&Env>,
    ) -> Check<Data> {
        if matches!(value, Data::Never(_)) {
            return Ok(value);
        }
        if let Data::Choice(i) = value {
            return self.each_member(i, site, |d, item| {
                d.symbol_argument(item, tags, site, caller)
            });
        }
        if let Data::Variant(slot, origin) = value {
            return self.dispatch_variant(slot, origin, site, |d, item| {
                d.symbol_argument(item, tags, site, caller)
            });
        }
        let Data::Symbol(Tag::Symbol(name), supplied) = value else {
            return Err(mismatch(site));
        };
        let tag = tags
            .children()
            .find(|tag| plain_identifier(tag) == Some(name.as_str()))
            .ok_or_else(|| mismatch(site))?;
        let explicit = supplied.is_some();
        let arg = supplied.map(Rc::unwrap_or_clone).unwrap_or_else(Data::unit);
        let checked = match payload(&tag)? {
            Some(ty) if let Some(nested) = annotation(&ty) => {
                self.symbol_argument(arg, &nested, site, caller)?
            }
            Some(ty)
                if let Some(arrow) = ty
                    .last_child()
                    .filter(|node| node.kind() == K::TypeArrowTail) =>
            {
                match caller {
                    Some(env) => self.tagged_callback(env, arg, site, &ty, arrow)?,
                    None => self.bind_checked_arrow(arg, &ty, site)?,
                }
            }
            Some(ty)
                if let Some(env) = caller
                    && let Some(inner) = Parameter::read(self.lib, self.link, &ty) =>
            {
                self.bind_tagged_parameter(inner, arg, site, env)?
            }
            Some(ty) => {
                let arg = match caller {
                    Some(env) => self.hidden_callback(env, arg),
                    None => arg,
                };
                if product::parameter_variable(&ty).is_some() {
                    arg
                } else if let Some((path, _)) = self.open_collection(&ty) {
                    self.checked_collection(arg, &path, site)?
                } else {
                    self.expect(arg, &ty, site)?
                }
            }
            None => references::unit(arg, site)?,
        };
        Ok(Data::Symbol(
            Tag::Symbol(name),
            explicit.then(|| Rc::new(checked)),
        ))
    }
}
