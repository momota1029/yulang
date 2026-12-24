//! A finite sum between the record and its recursive child. The
//! option is itself stored as a handle, so a missing child never
//! requires a dummy node or a special tag in the parent family.
use super::*;

pub(super) struct Optional {
    pub(super) root: usize,
    child: usize,
    just: (Key, usize),
    nil: (Key, usize),
}

impl Optional {
    pub(super) fn declare(d: &mut Driver<'_>, family: usize, site: &Node) -> Check<Self> {
        let [just, nil] = d.lib.option_tags().ok_or_else(|| unsupported(site))?;
        let root = d.opaque(Kind::Closure);
        let child = d.opaque(Kind::Closure);
        d.effects.origins.insert(child, family);
        let mut cases = Vec::new();
        for mut body in [
            Tag::Enum(just).build(Data::Variant(child, None)),
            Data::Symbol(Tag::Enum(nil), None),
        ] {
            let layout = Driver::capture_layout(&mut body, site)?;
            cases.push(escape::Alternative {
                tag: d.steps.len(),
                other: Vec::new(),
                body,
            });
            d.emit_control(Control::Closing(Closing::Recipe { layout }));
        }
        let just = (just, cases[0].tag);
        let nil = (nil, cases[1].tag);
        d.effects.closures.insert(root, cases.into());
        Ok(Self {
            root,
            child,
            just,
            nil,
        })
    }
}

impl Pack<'_> {
    pub(super) fn optional(&mut self, d: &mut Driver<'_>, value: &Data) -> Check<usize> {
        let site = self.site;
        let option = self
            .tree
            .optional
            .as_ref()
            .ok_or_else(|| unsupported(site))?;
        if let Data::Variant(slot, origin) = value {
            let root = d.effects.origin(*slot);
            if root == option.root {
                return Ok(*slot);
            }
            if d.effects.trees.contains_key(&root) {
                return Err(mismatch(site));
            }
            let to = d.copy_closure(option.root, site)?;
            d.dispatch_variant(*slot, origin.clone(), site, |d, v| {
                let mut arm = Pack::new(self.tree, self.cases.as_deref_mut(), site);
                let from = arm.optional(d, &v)?;
                d.steps.push(Step::Set { to, from });
                Ok(Data::unit())
            })?;
            return Ok(to);
        }
        let tag = match value {
            Data::Symbol(Tag::Enum(key), None) if *key == option.nil.0 => option.nil.1,
            Data::Symbol(Tag::Enum(key), Some(x)) if *key == option.just.0 => {
                let from = self.node(d, x)?;
                d.steps.push(Step::Set {
                    to: option.child,
                    from,
                });
                option.just.1
            }
            _ => return Err(mismatch(site)),
        };
        let to = d.copy_closure(option.root, site)?;
        d.emit_control(Control::Closing(Closing::Make { tag, to }));
        Ok(to)
    }
}
