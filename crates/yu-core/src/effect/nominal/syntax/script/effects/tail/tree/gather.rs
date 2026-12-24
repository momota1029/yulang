//! A column of recursive children can cross a fold or conditional
//! without opening the constructors or shortening their lifetimes.
use super::*;

type Format = (Rc<Tree>, Option<lists::Entry>);

impl Driver<'_> {
    fn children_format(&self, value: &Data, site: &Node) -> Option<Format> {
        let items = match value {
            Data::Packed(xs) => return Some((self.data_tree(xs.array)?, xs.entry)),
            Data::List(xs) => xs,
            _ => return None,
        };
        let element = |x: &Data| match x {
            Data::Variant(i, _) => self.data_tree(*i).or_else(|| {
                // Joining an existing child with a new constructor
                // can produce a fresh dispatch table. Only a closed
                // family has a unique layout across such branches.
                let arms = self.effects.closures.get(&self.effects.origin(*i))?;
                let Data::Symbol(Tag::Enum(k), _) = &arms.first()?.body else {
                    return None;
                };
                let root = self.effects.tree_owners.get(&TreeFamily::Enum(k.owner))?;
                self.data_tree(*root)
            }),
            Data::Symbol(Tag::Enum(k), _) => {
                let root = self.effects.tree_owners.get(&TreeFamily::Enum(k.owner))?;
                self.data_tree(*root)
            }
            Data::Record(Some(_), _) => {
                let owner = TreeFamily::Struct(self.tree_record_id(x)?);
                self.data_tree(*self.effects.tree_owners.get(&owner)?)
            }
            _ => None,
        };
        // The table and the scalar side must come from the same
        // declaration, even if the recipe for a pair is shared.
        items.iter().find_map(|x| {
            if let Some(tree) = element(x) {
                return Some((tree, None));
            }
            let Data::Tuple(pair) = x else { return None };
            if pair.len() != 2 {
                return None;
            }
            for scalar in 0..2 {
                if let Some(tree) = element(&pair[1 - scalar])
                    && let Some(entry) = tree
                        .pairs
                        .iter()
                        .find(|p| {
                            p.entry.scalar == scalar
                                && pair[scalar].clone().require(p.entry.base, site).is_ok()
                        })
                        .map(|p| p.entry)
                {
                    return Some((tree, Some(entry)));
                }
            }
            None
        })
    }

    fn pack_children(&mut self, shape: &Format, v: &Data, site: &Node) -> Check<Rc<lists::Packed>> {
        let (tree, entry) = shape;
        let list = self.demand_children(v.clone(), tree.owner, *entry, site)?;
        Pack::new(tree, None, site).list(self, &list)
    }

    // The three cells have one lifetime. A write can change the
    // visible slice as well as its backing array.
    fn set_window(&mut self, to: &lists::Packed, from: &lists::Packed) {
        for (to, from) in [(to.array, from.array), (to.lo, from.lo), (to.hi, from.hi)] {
            if to != from {
                self.steps.push(Step::Set { to, from });
            }
        }
    }

    pub(in super::super::super::super) fn freeze_window(
        &mut self,
        xs: &lists::Packed,
        site: &Node,
    ) -> Check<Data> {
        // slot(Read(i)) aliases i, so both endpoints need fresh
        // storage even when the input is the entire backing array.
        let copy = lists::Packed {
            array: self.copy_closure(xs.array, site)?,
            lo: self.transfer_cell(Expr::Read(xs.lo + 1)),
            hi: self.transfer_cell(Expr::Read(xs.hi + 1)),
            ..xs.clone()
        };
        self.set_window(&copy, xs);
        Ok(Data::Packed(Rc::new(copy)))
    }

    pub(in super::super::super::super) fn write_window(
        &mut self,
        xs: &lists::Packed,
        value: &Data,
        site: &Node,
    ) -> Check<()> {
        let tree = self.data_tree(xs.array).ok_or_else(|| unsupported(site))?;
        let from = self.pack_children(&(tree, xs.entry), value, site)?;
        self.set_window(xs, &from);
        Ok(())
    }

    pub(in super::super::super::super) fn gather_children(
        &mut self,
        a: &Data,
        b: &Data,
        branch: Option<usize>,
        site: &Node,
    ) -> Check<Option<Data>> {
        if !matches!(a, Data::Packed(_) | Data::List(_) | Data::Sequence(_))
            || !matches!(b, Data::Packed(_) | Data::List(_) | Data::Sequence(_))
            || !matches!(a, Data::Packed(_) | Data::List(_))
                && !matches!(b, Data::Packed(_) | Data::List(_))
        {
            return Ok(None);
        }
        let Some(shape) = self
            .children_format(a, site)
            .or_else(|| self.children_format(b, site))
        else {
            return Ok(None);
        };
        let tree = &shape.0;
        let array = self.copy_closure(tree.root, site)?;
        let out = if let Some(branch) = branch {
            let out = lists::Packed {
                owner: tree.owner,
                entry: shape.1,
                array,
                lo: self.transfer_cell(Expr::Literal(Value::Num(0.into()))),
                hi: self.transfer_cell(Expr::Literal(Value::Num(0.into()))),
                origin: None,
            };
            // In particular, never read the missing first element on
            // the empty-source path. Only the selected arm may pack.
            let Step::Unless { test, .. } = self.steps[branch] else {
                return Err(unsupported(site));
            };
            let gate = self.steps.len();
            self.steps.push(Step::Unless {
                test,
                target: usize::MAX,
            });
            let yes = self.pack_children(&shape, a, site)?;
            self.set_window(&out, &yes);
            let skip = self.steps.len();
            self.steps.push(Step::Jump(usize::MAX));
            self.patch(gate);
            let no = self.pack_children(&shape, b, site)?;
            self.set_window(&out, &no);
            self.patch(skip);
            out
        } else {
            let left = self.pack_children(&shape, a, site)?;
            let right = self.pack_children(&shape, b, site)?;
            let parts = [&left, &right].map(|xs| [xs.array, xs.lo, xs.hi]);
            self.emit_control(Control::Closing(Closing::AppendChildren {
                parts,
                to: array,
            }));
            let hi = self.slot(Expr::Binary(
                Op::Add,
                Box::new(left.len()),
                Box::new(right.len()),
            ));
            lists::Packed {
                owner: tree.owner,
                entry: shape.1,
                array,
                lo: self.slot(Expr::Literal(Value::Num(0.into()))),
                hi,
                origin: None,
            }
        };
        Ok(Some(Data::Packed(Rc::new(out))))
    }
}
