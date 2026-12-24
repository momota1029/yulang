//! The slice still holds one handle per element. For a pair, that
//! handle selects a product recipe with a scalar and one child handle.
use super::*;

pub(super) struct Pair {
    pub(super) entry: lists::Entry,
    pub(super) root: usize,
    pub(super) tag: usize,
    scalar: usize,
    child: usize,
}

impl Pair {
    pub(super) fn declare(
        d: &mut Driver<'_>,
        family: usize,
        fields: &[Payload],
        site: &Node,
    ) -> Check<Vec<Self>> {
        let mut entries = Vec::new();
        for field in fields {
            field.entry_types(&mut |entry| {
                if !entries.contains(&entry) {
                    entries.push(entry);
                }
            });
        }
        entries
            .into_iter()
            .map(|entry| {
                let root = d.opaque(Kind::Closure);
                let scalar = d.transfer_cell(Expr::Literal(Driver::filler(entry.base)));
                let child = d.opaque(Kind::Closure);
                d.effects.origins.insert(child, family);
                let data = entry.pair(
                    Data::Scalar(entry.base, Expr::Read(scalar + 1)),
                    Data::Variant(child, None),
                );
                let case = d.recipe(Data::Tuple(data.into()), site)?;
                let tag = case.tag;
                d.effects.closures.insert(root, Rc::from([case]));
                Ok(Self {
                    entry,
                    root,
                    tag,
                    scalar,
                    child,
                })
            })
            .collect()
    }
}

impl Pack<'_> {
    pub(super) fn pair(&mut self, d: &mut Driver<'_>, pair: &Pair, value: &Data) -> Check<usize> {
        let (key, child) = pair.entry.split(value).ok_or_else(|| mismatch(self.site))?;
        let scalar = d.slot(key.clone().require(pair.entry.base, self.site)?);
        let child = self.node(d, child)?;
        // A nested child can use this very recipe. Stage both values only
        // when the child is complete and immediately capture the product.
        d.steps.push(Step::Set {
            to: pair.scalar,
            from: scalar,
        });
        d.steps.push(Step::Set {
            to: pair.child,
            from: child,
        });
        let to = d.copy_closure(pair.root, self.site)?;
        d.emit_control(Control::Closing(Closing::Make { tag: pair.tag, to }));
        Ok(to)
    }
}
