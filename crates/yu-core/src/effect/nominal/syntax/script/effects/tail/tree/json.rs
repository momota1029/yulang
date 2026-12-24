//! Bind both directions to the recursive table of the declared type.
//! A user-constructed object and a parsed object share all projections.
use super::*;
use crate::recursive::branch::handlers::JsonCall;

impl Driver<'_> {
    pub(in super::super::super::super) fn json_call(
        &mut self,
        owner: usize,
        parse: bool,
        input: Data,
        site: &Node,
    ) -> Check<Data> {
        let tree = self
            .tree_table(TreeFamily::Enum(owner), None, None, site)?
            .ok_or_else(|| unsupported(site))?;
        let from = if parse {
            self.slot(input.require(Base::Str, site)?)
        } else {
            Pack::new(&tree, None, site).node(self, &input)?
        };
        let text = Ty::Scalar(Base::Str);
        let value = if parse {
            Data::Variant(tree.root, None)
        } else {
            self.fresh_port(text).data(Some(text))
        };
        let ok = self.recipe(Tag::Ok(None).build(value), site)?;
        let why = self.fresh_port(text).data(Some(text));
        let err = self.recipe(Tag::Err.build(why), site)?;
        let to = self.opaque(Kind::Closure);
        let tag = |name: &str| {
            let key = self
                .types
                .constructor(owner, name)
                .ok_or_else(|| unsupported(site))?;
            Ok(tree.recipes[key.tag].tag)
        };
        let [pair] = tree.pairs.as_slice() else {
            return Err(unsupported(site));
        };
        if pair.entry.scalar != 0 || pair.entry.base != Base::Str {
            return Err(unsupported(site));
        }
        let call = JsonCall {
            parse,
            from,
            to,
            success: ok.tag,
            failure: err.tag,
            null: tag("null")?,
            boolean: tag("boolean")?,
            number: tag("number")?,
            string: tag("string")?,
            array: tag("array")?,
            object: tag("object")?,
            pair: pair.tag,
        };
        self.effects.closures.insert(to, Rc::from([ok, err]));
        self.emit_control(Control::Closing(Closing::Json(Box::new(call))));
        Ok(Data::Variant(to, None))
    }
}
