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

impl Driver<'_> {
    pub(super) fn expect_symbol(&mut self, value: Data, tags: &Node, site: &Node) -> Check<Data> {
        if let Data::Variant(slot, origin) = value {
            return self.dispatch_variant(slot, origin, site, |d, item| {
                d.expect_symbol(item, tags, site)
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
            Some(ty) if product::parameter_variable(&ty).is_some() => arg,
            Some(ty) if let Some((path, _)) = self.open_collection(&ty) => {
                self.checked_collection(arg, &path, site)?
            }
            Some(ty) => self.expect(arg, &ty, site)?,
            None => references::unit(arg, site)?,
        };
        Ok(Data::Symbol(
            Tag::Symbol(name),
            explicit.then(|| Rc::new(checked)),
        ))
    }
}
