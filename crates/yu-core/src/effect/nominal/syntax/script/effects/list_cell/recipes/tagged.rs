//! Keep each resolved constructor and its owner as part of the
//! recipe. A nullary constructor ends the path without a slot. For
//! a final product or scalar only the payload is transferred.
//! See TaggedRows.read_iff and TaggedRows.stable.
use super::*;
use crate::effect::nominal::Key;

#[cfg(test)]
mod replay;

impl Driver<'_> {
    pub(super) fn tree_slots(&mut self, path: &[Key], owner: usize, site: &Node) -> Check<Data> {
        let tree = self
            .item_tree(owner, site)?
            .ok_or_else(|| unsupported(site))?;
        let Port::Variant(slot) = tree.port(self) else {
            unreachable!()
        };
        let mut row = Data::Variant(slot, None);
        for key in path.iter().rev() {
            row = Tag::Enum(*key).build(row);
        }
        Ok(row)
    }

    pub(super) fn make_tree_item(
        &mut self,
        array: usize,
        value: &Data,
        site: &Node,
    ) -> Check<Option<usize>> {
        // A recursive child has one handle. Preserve any wrappers
        // together with that handle, without reopening the child's
        // table as another alternative of the enclosing list.
        let mut path = Vec::new();
        let mut source = value;
        while let Some(owner) = self.item_owner(source) {
            if let Some(tree) = self.item_tree(owner, site)? {
                let (tag, slots) =
                    self.loop_recipe(array, ItemShape::Tree(path.into(), owner), site)?;
                let mut target = &slots;
                while let Data::Symbol(_, Some(v)) = target {
                    target = v;
                }
                let Data::Variant(dest, _) = target else {
                    unreachable!()
                };
                let Port::Variant(from) = tree.pack(self, source.clone(), site)? else {
                    unreachable!()
                };
                #[cfg(test)]
                self.observe_tree_item(owner, from, *dest);
                self.steps.push(Step::Set { to: *dest, from });
                let to = self.opaque(Kind::Closure);
                self.emit_control(Control::Closing(Closing::Make { tag, to }));
                return Ok(Some(to));
            }
            let Data::Symbol(Tag::Enum(k), Some(next)) = source else {
                break;
            };
            path.push(*k);
            source = next;
        }
        Ok(None)
    }

    pub(super) fn tagged_slots(
        &mut self,
        path: &[Key],
        payload: Option<&RowShape>,
        site: &Node,
    ) -> Check<Data> {
        let mut value = payload
            .map(|layout| self.item_slots(layout, site))
            .transpose()?;
        for k in path.iter().rev() {
            value = Some(Data::Symbol(Tag::Enum(*k), value.map(Rc::new)));
        }
        value.ok_or_else(|| mismatch(site))
    }

    pub(super) fn make_tagged_item(
        &mut self,
        array: usize,
        value: &Data,
        site: &Node,
    ) -> Check<Option<usize>> {
        let mut path = Vec::new();
        let mut body = value;
        let item = loop {
            let Data::Symbol(Tag::Enum(k), arg) = body else {
                if path.is_empty() {
                    return Ok(None);
                }
                let Some(layout) = lists::packet_shape(self, body, site) else {
                    return Ok(None);
                };
                break Some(layout);
            };
            path.push(*k);
            let Some(arg) = arg else {
                break None;
            };
            body = arg;
        };
        let shape = ItemShape::Tagged(path.into(), item);
        let (tag, slots) = self.loop_recipe(array, shape, site)?;
        #[cfg(test)]
        replay::observe(self, value, &slots, site);
        let mut target = &slots;
        let mut source = value;
        while let Data::Symbol(Tag::Enum(k), arg) = target {
            let Data::Symbol(Tag::Enum(other), data) = source else {
                return Err(mismatch(site));
            };
            if k != other {
                return Err(mismatch(site));
            }
            match (arg, data) {
                (Some(inner), Some(v)) => {
                    target = inner;
                    source = v;
                }
                (None, None) => break,
                _ => return Err(mismatch(site)),
            }
        }
        if !matches!(target, Data::Symbol(_, None)) {
            self.write_packet(target, source.clone(), site)?;
        }
        let to = self.opaque(Kind::Closure);
        self.emit_control(Control::Closing(Closing::Make { tag, to }));
        Ok(Some(to))
    }
}
