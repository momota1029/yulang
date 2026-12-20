//! RecursiveTags. A closed family has one dispatch table across a
//! recursive component. The recursive fields refer back to that table
//! through a slot, never by expanding the declaration again.
use super::*;
use crate::{
    effect::nominal::Key,
    recursive::branch::handlers::{Closing, Source},
};

#[derive(Clone, Copy)]
enum Field {
    Empty,
    Scalar(Base),
    Child,
    Children,
    Function,
}

struct Recipe {
    field: Field,
    tag: usize,
    first: usize,
}

pub(in super::super) struct Tree {
    owner: usize,
    root: usize,
    recipes: Vec<Recipe>,
}

impl Driver<'_> {
    fn tree_fields(&self, owner: usize) -> Option<Vec<Field>> {
        if self.types.layout(owner).0 != 0 {
            return None;
        }
        let name = self.types.enum_name(owner);
        let mut fields = Vec::new();
        for tag in 0..self.types.count(owner) {
            let key = Key { owner, tag };
            if !self.types.unary(key) {
                fields.push(Field::Empty);
                continue;
            }
            let layout = self.attached.variants.get(&Tag::Enum(key))?;
            let shape = &self.shapes[layout];
            let [(_, Some(ty))] = shape.ordered.as_slice() else {
                return None;
            };
            if !shape.positional {
                return None;
            }
            fields.push(if ty.first_child().is_none() {
                let actual = identifier(ty).ok()?;
                if actual == name {
                    Field::Child
                } else {
                    Field::Scalar(self.types_at(ty).aliases.primitive_at(ty, &actual)?)
                }
            } else if identifier(ty).as_deref() == Ok("list") {
                let element = one(&one(ty, K::TypeApplyArgument).ok()?, K::TypeExpression).ok()?;
                if element.first_child().is_some() || identifier(&element).ok()? != name {
                    return None;
                }
                Field::Children
            } else if ty.descendants().any(|n| n.kind() == K::TypeArrowTail) {
                Field::Function
            } else {
                return None;
            });
        }
        fields
            .iter()
            .any(|f| matches!(f, Field::Child | Field::Children))
            .then_some(fields)
    }

    fn declare_tree(
        &mut self,
        owner: usize,
        fields: Vec<Field>,
        site: &Node,
    ) -> Check<(Tree, Vec<escape::Alternative>)> {
        let root = self.opaque(Kind::Closure);
        let mut recipes = Vec::with_capacity(fields.len());
        let mut cases = Vec::new();
        for (tag, field) in fields.into_iter().enumerate() {
            let first = self.cells.len();
            let label = Tag::Enum(Key { owner, tag });
            recipes.push(Recipe {
                field,
                tag: self.steps.len(),
                first,
            });
            let mut body = match field {
                Field::Empty => Data::Symbol(label, None),
                Field::Scalar(b) => {
                    self.transfer_cell(Expr::Literal(Self::filler(b)));
                    label.build(Data::Scalar(b, Expr::Read(first + 1)))
                }
                Field::Child | Field::Children => {
                    let array = self.opaque(Kind::Closure);
                    self.effects.origins.insert(array, root);
                    if matches!(field, Field::Child) {
                        label.build(Data::Variant(array, None))
                    } else {
                        let lo = self.transfer_cell(Expr::Literal(Self::filler(Base::Int)));
                        let hi = self.transfer_cell(Expr::Literal(Self::filler(Base::Int)));
                        label.build(Data::Packed(Rc::new(lists::Packed {
                            owner,
                            array,
                            lo,
                            hi,
                            origin: None,
                        })))
                    }
                }
                // Function payloads carry their own code and protection
                // history, collected when packing the incoming tree.
                Field::Function => continue,
            };
            let layout = Self::capture_layout(&mut body, site)?;
            cases.push(escape::Alternative {
                tag: self.steps.len(),
                other: Vec::new(),
                body,
            });
            self.emit_control(Control::Closing(Closing::Recipe { layout }));
        }
        Ok((
            Tree {
                owner,
                root,
                recipes,
            },
            cases,
        ))
    }

    pub(super) fn enter_tree(&mut self, value: &mut Data, site: &Node) -> Check<()> {
        let owner = match value {
            Data::Symbol(Tag::Enum(key), _) => key.owner,
            Data::List(xs) if let Some(owner) = xs.owner() => owner,
            Data::Variant(slot, _) => {
                let root = self.effects.origin(*slot);
                if self.effects.trees.contains_key(&root) {
                    return Ok(());
                }
                let Some(Data::Symbol(Tag::Enum(key), _)) = self
                    .effects
                    .closures
                    .get(&root)
                    .and_then(|cases| cases.first())
                    .map(|v| &v.body)
                else {
                    return Ok(());
                };
                let owner = key.owner;
                if !self.all_tags(value, |tag| matches!(tag, Tag::Enum(k) if k.owner == owner)) {
                    return Ok(());
                }
                owner
            }
            _ => return Ok(()),
        };
        let Some(fields) = self.tree_fields(owner) else {
            return Ok(());
        };
        let (tree, mut cases) = self.declare_tree(owner, fields, site)?;
        let mut pack = Pack::new(&tree, Some(&mut cases), site);
        *value = match value {
            Data::List(_) => Data::Packed(pack.list(self, value)?),
            _ => Data::Variant(pack.node(self, value)?, None),
        };
        self.effects.closures.insert(tree.root, cases.into());
        self.effects.trees.insert(tree.root, Rc::new(tree));
        Ok(())
    }

    pub(super) fn reenter_tree(&mut self, index: usize, local: &mut Env, site: &Node) -> Check<()> {
        let frame = &self.effects.tails[index];
        let mut changes = Vec::new();
        for name in &frame.products {
            let (slot, list) = match frame.initial.get(name) {
                Some(Data::Variant(i, _)) => (*i, false),
                Some(Data::Packed(xs)) => (xs.array, true),
                _ => continue,
            };
            let root = self.effects.origin(slot);
            let Some(tree) = self.effects.trees.get(&root) else {
                continue;
            };
            match local.get(name) {
                Some(Data::Variant(i, _)) if !list && self.effects.origin(*i) == root => (),
                Some(Data::Packed(xs)) if list && self.effects.origin(xs.array) == root => (),
                _ => changes.push((name.clone(), tree.clone(), list)),
            }
        }
        for (name, tree, list) in changes {
            let x = local
                .names
                .get_mut(&name)
                .ok_or_else(|| unsupported(site))?;
            let mut pack = Pack::new(&tree, None, site);
            *x = if list {
                Data::Packed(pack.list(self, x)?)
            } else {
                Data::Variant(pack.node(self, x)?, None)
            };
        }
        Ok(())
    }

    pub(in super::super::super) fn packed_item(
        &mut self,
        xs: &lists::Packed,
        key: Expr,
        site: &Node,
    ) -> Check<Data> {
        let index = self.slot(key);
        let to = self.copy_closure(xs.array, site)?;
        self.emit_control(Control::Closing(Closing::Index {
            array: xs.array,
            index,
            to,
        }));
        Ok(Data::Variant(to, xs.origin.clone()))
    }
}

// The borrowed input keeps all Rc identities live for this pack. A
// shared subtree is encoded once even if reached through many paths.
struct Pack<'a> {
    tree: &'a Tree,
    cases: Option<&'a mut Vec<escape::Alternative>>,
    shared: HashMap<(Key, *const Data), usize>,
    site: &'a Node,
}

impl<'a> Pack<'a> {
    fn new(
        tree: &'a Tree,
        cases: Option<&'a mut Vec<escape::Alternative>>,
        site: &'a Node,
    ) -> Self {
        Self {
            tree,
            cases,
            shared: HashMap::new(),
            site,
        }
    }

    fn list(&mut self, d: &mut Driver<'_>, x: &Data) -> Check<Rc<lists::Packed>> {
        let owner = self.tree.owner;
        let xs = match x {
            Data::Packed(xs) if d.effects.origin(xs.array) == self.tree.root => {
                return Ok(xs.clone());
            }
            Data::List(xs) if xs.owner() == Some(owner) => xs,
            _ => return Err(unsupported(self.site)),
        };
        let layout = xs
            .iter()
            .map(|v| self.node(d, v).map(Source::Cell))
            .collect::<Check<_>>()?;
        let array = d.opaque(Kind::Closure);
        d.effects.origins.insert(array, self.tree.root);
        d.emit_control(Control::Closing(Closing::Pack { layout, to: array }));
        let lo = d.slot(Expr::Literal(Value::Num(0.into())));
        let hi = d.slot(Expr::Literal(Value::Num(xs.len().into())));
        Ok(Rc::new(lists::Packed {
            owner,
            array,
            lo,
            hi,
            origin: None,
        }))
    }

    fn node(&mut self, d: &mut Driver<'_>, x: &Data) -> Check<usize> {
        if let Data::Variant(i, origin) = x {
            let root = d.effects.origin(*i);
            if root == self.tree.root {
                return Ok(*i);
            }
            // A separately compiled family can point back to itself.
            // Never traverse an unrelated recursive table as syntax.
            if d.effects.trees.contains_key(&root) {
                return Err(unsupported(self.site));
            }
            let to = d.opaque(Kind::Closure);
            d.effects.origins.insert(to, self.tree.root);
            d.dispatch_variant(*i, origin.clone(), self.site, |d, v| {
                // Each branch owns its temporaries. Only its result
                // crosses the join, never a cached slot of another arm.
                let mut arm = Pack::new(self.tree, self.cases.as_deref_mut(), self.site);
                let from = arm.node(d, &v)?;
                d.steps.push(Step::Set { to, from });
                Ok(Data::unit())
            })?;
            return Ok(to);
        }
        let Data::Symbol(Tag::Enum(key), arg) = x else {
            return Err(unsupported(self.site));
        };
        if key.owner != self.tree.owner {
            return Err(mismatch(self.site));
        }
        let id = arg.as_ref().map_or(std::ptr::null(), Rc::as_ptr);
        if let Some(slot) = self.shared.get(&(*key, id)) {
            return Ok(*slot);
        }
        let recipe = &self.tree.recipes[key.tag];
        let first = recipe.first;
        match (recipe.field, arg.as_deref()) {
            (Field::Empty, None) => (),
            (Field::Scalar(base), Some(v)) => {
                let from = d.slot(v.clone().require(base, self.site)?);
                d.steps.push(Step::Set { to: first, from });
            }
            (Field::Child, Some(v)) => {
                let from = self.node(d, v)?;
                d.steps.push(Step::Set { to: first, from });
            }
            (Field::Children, Some(v)) => {
                let xs = self.list(d, v)?;
                for (n, from) in [xs.array, xs.lo, xs.hi].into_iter().enumerate() {
                    d.steps.push(Step::Set {
                        to: first + n,
                        from,
                    });
                }
            }
            (Field::Function, Some(v)) if v.callable() => {
                let cases = self
                    .cases
                    .as_deref_mut()
                    .ok_or_else(|| unsupported(self.site))?;
                let Port::Variant(slot) = d.close_value(x.clone(), self.site)? else {
                    return Err(mismatch(self.site));
                };
                cases.extend_from_slice(&d.effects.closures[&slot]);
                d.effects.origins.insert(slot, self.tree.root);
                self.shared.insert((*key, id), slot);
                return Ok(slot);
            }
            _ => return Err(unsupported(self.site)),
        }
        let to = d.opaque(Kind::Closure);
        d.effects.origins.insert(to, self.tree.root);
        d.emit_control(Control::Closing(Closing::Make {
            tag: recipe.tag,
            to,
        }));
        self.shared.insert((*key, id), to);
        Ok(to)
    }
}
