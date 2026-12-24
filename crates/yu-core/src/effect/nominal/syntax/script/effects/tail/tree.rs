//! RecursiveTags. A closed family has one dispatch table across a
//! recursive component. The recursive fields refer back to that table
//! through a slot, never by expanding the declaration again.
use super::*;
use crate::{
    effect::nominal::Key,
    recursive::branch::handlers::{Closing, Source},
};

mod payload;
use payload::Payload;

struct Recipe {
    payload: Payload,
    tag: usize,
    first: usize,
}

pub(in super::super) struct Tree {
    owner: usize,
    root: usize,
    recipes: Vec<Recipe>,
}

impl Driver<'_> {
    fn declare_tree(
        &mut self,
        owner: usize,
        fields: Vec<Payload>,
        site: &Node,
    ) -> Check<(Tree, Vec<escape::Alternative>)> {
        let root = self.opaque(Kind::Closure);
        let mut recipes = Vec::with_capacity(fields.len());
        let mut cases = Vec::new();
        let mut parameters = vec![None; self.types.layout(owner).0];
        for (tag, payload) in fields.into_iter().enumerate() {
            let first = self.cells.len();
            let body = payload.template(self, Key { owner, tag }, root, &mut parameters);
            recipes.push(Recipe {
                payload,
                tag: self.steps.len(),
                first,
            });
            let Some(mut body) = body else { continue };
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

    // The parent recipe's scratch is dead outside the Set ... Make
    // sequence. A builder and its consumer can share one table, even
    // when the builder starts without an argument of the result type.
    fn tree_table(
        &mut self,
        owner: usize,
        value: Option<&mut Data>,
        site: &Node,
    ) -> Check<Option<Rc<Tree>>> {
        if let Some(root) = self.effects.tree_owners.get(&owner) {
            let tree = self.effects.trees[root].clone();
            if let Some(value) = value {
                Pack::new(&tree, None, site).input(self, value)?;
            }
            return Ok(Some(tree));
        }
        let Some(fields) = self.tree_fields(owner) else {
            return Ok(None);
        };
        let closed = !fields.iter().any(|f| matches!(f, Payload::Function));
        if !closed && value.is_none() {
            return Ok(None);
        }
        let (tree, mut cases) = self.declare_tree(owner, fields, site)?;
        if let Some(value) = value {
            Pack::new(&tree, Some(&mut cases), site).input(self, value)?;
        }
        let tree = Rc::new(tree);
        self.effects.closures.insert(tree.root, cases.into());
        if closed && self.types.layout(owner).0 == 0 {
            self.effects.tree_owners.insert(owner, tree.root);
        }
        self.effects.trees.insert(tree.root, tree.clone());
        Ok(Some(tree))
    }

    pub(super) fn tree_result(
        &mut self,
        f: &Definition,
        local: &Env,
        site: &Node,
    ) -> Check<Option<products::Return>> {
        let resolved = f.inferred.get().and_then(|s| s.enum_result(f.params.len()));
        let Some((owner, input)) = resolved else {
            return Ok(None);
        };
        if self.types.layout(owner).0 != 0
            && let Some(bindings::Param::Pattern { node, .. }) = input.map(|i| &f.params[i])
            && let Ok(pattern) = bindings::BindingShape::read_parameter(node)
            && pattern.head.kind() == K::IdentifierPattern
            && let Some(Data::Variant(slot, _)) = local.get(&identifier(&pattern.head)?)
            && let Some(tree) = self.effects.trees.get(&self.effects.origin(*slot))
            && tree.owner == owner
        {
            return Ok(Some(products::Return::Tree(tree.clone())));
        }
        Ok(self
            .tree_table(owner, None, site)?
            .map(products::Return::Tree))
    }

    // An open comparison may postpone a definition's scheme. Only
    // a complete constructor application in result position can
    // establish this return convention before the first recursive use.
    pub(in super::super::super) fn recursive_constructor(&mut self, owner: usize, site: &Node) {
        let Some(frame) = self.effects.tails.last() else {
            return;
        };
        let Target::Definition(body, _) = &frame.target else {
            return;
        };
        if !frame.transferable
            || frame.product_result.is_some()
            || !frame.returns.is_empty()
            || !tail_position(site, body, false)
        {
            return;
        }
        let mut candidates = frame.products.iter().filter_map(|name| {
            let Data::Variant(i, _) = frame.initial.get(name)? else {
                return None;
            };
            let tree = self.effects.trees.get(&self.effects.origin(*i))?;
            (tree.owner == owner).then_some(tree.clone())
        });
        if let Some(table) = candidates.next()
            && candidates.all(|other| other.root == table.root)
        {
            self.effects.tails.last_mut().unwrap().product_result =
                Some(products::Return::Tree(table));
        }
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
        self.tree_table(owner, Some(value), site)?;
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

impl Tree {
    pub(super) fn port(&self, d: &mut Driver<'_>) -> Port {
        let slot = d.opaque(Kind::Closure);
        d.effects.origins.insert(slot, self.root);
        Port::Variant(slot)
    }

    pub(super) fn pack(&self, d: &mut Driver<'_>, result: Data, site: &Node) -> Check<Port> {
        Ok(Port::Variant(Pack::new(self, None, site).node(d, &result)?))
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

    fn input(&mut self, d: &mut Driver<'_>, x: &mut Data) -> Check<()> {
        *x = match x {
            Data::List(_) => Data::Packed(self.list(d, x)?),
            _ => Data::Variant(self.node(d, x)?, None),
        };
        Ok(())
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
        if matches!(recipe.payload, Payload::Function) {
            if !arg.as_deref().is_some_and(Data::callable) {
                return Err(unsupported(self.site));
            }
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
        self.stage(d, &recipe.payload, arg.as_deref(), recipe.first)?;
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
