//! RecursiveTags. A closed family has one dispatch table across a
//! recursive component. The recursive fields refer back to that table
//! through a slot, never by expanding the declaration again.
use super::*;
use crate::{
    effect::nominal::Key,
    recursive::branch::handlers::{Closing, Source},
};

mod argument;
mod callbacks;
mod entries;
mod gather;
mod json;
use entries::Pair;
mod optional;
mod payload;
#[cfg(test)]
mod stored;
use optional::Optional;
use payload::Payload;
use rows::TreeArgument as Argument;

struct Recipe {
    payload: Payload,
    tag: usize,
    first: usize,
}

pub(in super::super) struct Tree {
    owner: TreeFamily,
    root: usize,
    recipes: Vec<Recipe>,
    optional: Option<Optional>,
    pairs: Vec<Pair>,
    arguments: Vec<Argument>,
    pub(in super::super) callbacks: std::collections::BTreeMap<usize, usize>,
}

impl Driver<'_> {
    pub(super) fn has_nullary_input(&self, f: &Definition, local: &Env) -> bool {
        if !local
            .names
            .values()
            .any(|v| matches!(v, Data::Symbol(Tag::Enum(_), None)))
        {
            return false;
        }
        f.params.iter().any(|param| {
            let bindings::Param::Pattern {
                node, effective, ..
            } = param
            else {
                return false;
            };
            let Some(key) = effective.open(node).and_then(|p| identifier(&p.head).ok()) else {
                return false;
            };
            let Some(Data::Symbol(Tag::Enum(k), None)) = local.get(&key) else {
                return false;
            };
            let owner = TreeFamily::Enum(k.owner);
            self.types.layout(k.owner).0 > 0
                && (self.tree_fields(owner).is_some()
                    || !self.optional_value(&Data::Symbol(Tag::Enum(*k), None), node)
                        && self.state_fields(owner).is_some()
                        && changes_at_a_back_edge(f, &key))
        })
    }

    pub(in super::super::super) fn tree_parameters(&self, slot: usize) -> Option<&[Argument]> {
        let tree = self.effects.trees.get(&self.effects.origin(slot))?;
        // A scalar column cannot witness a function argument.
        tree.callbacks.is_empty().then_some(&tree.arguments)
    }

    // A fixed node recipe can be shared at a control join. A callable
    // parameter has a separate table, so opening every recursive child
    // here would only unfold the same recipe. A constructor introducing
    // a function alternative still needs its original protection path.
    pub(in super::super) fn data_tree(&self, slot: usize) -> Option<Rc<Tree>> {
        let tree = self.effects.trees.get(&self.effects.origin(slot))?;
        tree.recipes
            .iter()
            .all(|r| !matches!(r.payload, Payload::Function))
            .then(|| tree.clone())
    }

    pub(in super::super::super) fn tree_accumulator(
        &mut self,
        seed: &mut Data,
        step: &Data,
        source: &Data,
        site: &Node,
    ) -> Check<()> {
        self.register_accumulator(seed, step, source, site, None)
    }

    fn register_accumulator(
        &mut self,
        seed: &mut Data,
        step: &Data,
        source: &Data,
        site: &Node,
        path: Option<(&str, &[usize])>,
    ) -> Check<()> {
        // The recursive field of a nominal accumulator keeps the
        // parent's type arguments, including repetitions and reorderings.
        if let Data::Record(Some(name), fields) = seed
            && let Some(shape) = self.shapes.get(name)
        {
            let root = path.map_or(name.as_str(), |(owner, _)| owner);
            let mut mapped = Vec::new();
            for (key, annotation) in &shape.ordered {
                let Some(ty) = annotation else {
                    continue;
                };
                let Some(slots) = shape
                    .applied_enums
                    .get(ty)
                    .map(|x| &x.1)
                    .or_else(|| shape.applied_structs.get(ty).map(|x| &x.1))
                else {
                    continue;
                };
                let items = slots
                    .iter()
                    .map(|&i| match path {
                        None => Some(i),
                        Some((_, outer)) => outer.get(i).copied(),
                    })
                    .collect::<Option<Vec<_>>>()
                    .ok_or_else(|| unsupported(site))?;
                mapped.push((key.clone(), items));
            }
            for (key, items) in mapped {
                if let Some(field) = Rc::make_mut(fields).get_mut(&key) {
                    self.register_accumulator(field, step, source, site, Some((root, &items)))?;
                }
            }
        } else if let Data::Symbol(Tag::Enum(k), _) = seed
            && self
                .tree_fields(TreeFamily::Enum(k.owner))
                .is_some_and(|xs| xs.iter().all(|p| !matches!(p, Payload::Function)))
        {
            let hint = self.fold_tree(k.owner, step, source, site, path);
            self.enter_tree(seed, hint, site)?;
        }
        Ok(())
    }

    fn declare_tree(
        &mut self,
        owner: TreeFamily,
        fields: Vec<Payload>,
        argument::Inputs {
            arguments,
            callbacks,
        }: argument::Inputs,
        site: &Node,
    ) -> Check<(Tree, Vec<escape::Alternative>)> {
        let root = self.opaque(Kind::Closure);
        let pairs = Pair::declare(self, root, &fields, site)?;
        let optional = fields
            .iter()
            .any(Payload::needs_option)
            .then(|| Optional::declare(self, root, site))
            .transpose()?;
        let mut recipes = Vec::with_capacity(fields.len());
        let mut cases = Vec::new();
        let mut parameters = payload::Parameters {
            inputs: arguments.iter().map(|a| (a, None)).collect(),
            callbacks: &callbacks,
            choices: Vec::new(),
        };
        for (tag, payload) in fields.into_iter().enumerate() {
            let first = self.cells.len();
            let body = payload.template(self, owner, tag, root, optional.as_ref(), &mut parameters);
            Argument::tree_options(self, std::mem::take(&mut parameters.choices), site)?;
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
        let callbacks = callbacks
            .iter()
            .map(|&i| {
                parameters.inputs[i]
                    .1
                    .map(|slot| (i, slot))
                    .ok_or_else(|| unsupported(site))
            })
            .collect::<Check<_>>()?;
        Ok((
            Tree {
                owner,
                root,
                recipes,
                optional,
                pairs,
                arguments,
                callbacks,
            },
            cases,
        ))
    }

    // Each pass has its own table and register numbers. Persist the
    // closed declaration alone, then rebuild the handle for this pass.
    pub(in super::super) fn item_tree(
        &mut self,
        id: usize,
        site: &Node,
    ) -> Check<Option<Rc<Tree>>> {
        let owner = TreeFamily::Enum(id);
        if self.types.layout(id).0 != 0 {
            return Ok(None);
        }
        let Some(fields) = self.tree_fields(owner) else {
            return Ok(None);
        };
        if let Some(root) = self.effects.tree_owners.get(&owner) {
            return Ok(Some(self.effects.trees[root].clone()));
        }
        self.install_tree(owner, fields, None, None, site)
    }

    pub(in super::super::super) fn renderable_tree(&self, slot: usize) -> bool {
        self.data_tree(slot)
            .is_some_and(|tree| matches!(tree.owner, TreeFamily::Enum(_)))
    }

    pub(in super::super::super) fn stored_tree_owner(&self, slot: usize) -> Option<usize> {
        // Only a closed declaration with no type arguments has
        // one canonical table throughout this pass.
        let tree = self.effects.trees.get(&self.effects.origin(slot))?;
        let TreeFamily::Enum(id) = tree.owner else {
            return None;
        };
        (self.effects.tree_owners.get(&tree.owner) == Some(&tree.root)).then_some(id)
    }

    pub(in super::super) fn item_owner(&self, v: &Data) -> Option<usize> {
        if let Data::Variant(i, _) = v
            && let Some(id) = self.stored_tree_owner(*i)
        {
            return Some(id);
        }
        self.enum_owner(v)
    }

    // The parent recipe's scratch is dead outside the Set ... Make
    // sequence. A builder and its consumer can share one table, even
    // when the builder starts without an argument of the result type.
    fn tree_table(
        &mut self,
        owner: TreeFamily,
        value: Option<&mut Data>,
        hint: Option<rows::TreePort<'_>>,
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
        self.install_tree(owner, fields, value, hint, site)
    }

    // The state of a recursion takes a new tag at a back edge. Give a
    // plain sum the same table as a recursive family.
    pub(super) fn enter_state(
        &mut self,
        value: &mut Data,
        f: &Definition,
        name: &str,
        site: &Node,
    ) -> Check<()> {
        let Some(owner) = self.enum_owner(value) else {
            return Ok(());
        };
        let family = TreeFamily::Enum(owner);
        // A type argument is a register in every table. A function has
        // its own code, so a family that holds one keeps a static tag.
        if self.types.layout(owner).0 > 0
            && (self.enum_cases(value).any(products::carries_function)
                || rows::TreePort::Input(f, name)
                    .arguments(family, &mut { PRODUCT_LIMIT }, PRODUCT_DEPTH)
                    .is_none())
        {
            return Ok(());
        }
        let hint = Some(rows::TreePort::Input(f, name));
        if self.effects.tree_owners.contains_key(&family) {
            self.tree_table(family, Some(value), hint, site)?;
        } else if let Some(fields) = self.state_fields(family) {
            self.install_tree(family, fields, Some(value), hint, site)?;
        }
        Ok(())
    }

    fn install_tree(
        &mut self,
        owner: TreeFamily,
        fields: Vec<Payload>,
        value: Option<&mut Data>,
        hint: Option<rows::TreePort<'_>>,
        site: &Node,
    ) -> Check<Option<Rc<Tree>>> {
        let closed = !fields.iter().any(|f| matches!(f, Payload::Function));
        if !closed && value.is_none() {
            return Ok(None);
        }
        let arguments =
            Argument::tree_arguments(self, owner, &fields, value.as_deref(), hint, site)?;
        let (tree, mut cases) = self.declare_tree(owner, fields, arguments, site)?;
        if let Some(value) = value {
            Pack::new(&tree, Some(&mut cases), site).input(self, value)?;
        }
        let tree = Rc::new(tree);
        self.effects.closures.insert(tree.root, cases.into());
        if closed && self.tree_arity(owner) == 0 {
            self.effects.tree_owners.insert(owner, tree.root);
        }
        self.effects.trees.insert(tree.root, tree.clone());
        Ok(Some(tree))
    }

    pub(super) fn sum_result(
        &mut self,
        index: usize,
        f: &Definition,
        site: &Node,
    ) -> Check<Option<products::Return>> {
        let inputs = f.params.len() + usize::from(f.receiver.is_some());
        let Some(scheme) = f.inferred.get() else {
            return Ok(None);
        };
        let initial = &self.effects.tails[index].initial;
        let (id, input) = if let Some((TreeFamily::Enum(id), _)) = scheme.enum_result(inputs) {
            (id, None)
        } else {
            let Some(value) = scheme
                .forwarded_input(f)
                .and_then(|name| initial.get(&name))
            else {
                return Ok(None);
            };
            if let Data::Variant(slot, _) = value
                && let Some(tree) = self.data_tree(*slot)
            {
                return Ok(Some(products::Return::Tree(tree)));
            }
            let Some(id) = self.enum_owner(value) else {
                return Ok(None);
            };
            (id, Some(value))
        };
        let owner = TreeFamily::Enum(id);
        if self
            .lib
            .option_tags()
            .is_some_and(|[key, _]| key.owner == id)
        {
            return Ok(None);
        }
        if let Some(root) = self.effects.tree_owners.get(&owner) {
            return Ok(Some(products::Return::Tree(
                self.effects.trees[root].clone(),
            )));
        }
        let Some(fields) = self.state_fields(owner) else {
            return Ok(None);
        };
        let hint = if self.tree_arity(owner) == 0 {
            None
        } else if let Some(value) = input {
            let argument::Inputs {
                arguments: args,
                callbacks,
            } = Argument::tree_arguments(self, owner, &fields, Some(value), None, site)?;
            if !callbacks.is_empty() {
                return Ok(None);
            }
            Some(rows::TreePort::Applied(owner, args))
        } else {
            let Some(hint) = self.recursive_sum(f, initial, id) else {
                return Ok(None);
            };
            Some(hint)
        };
        Ok(self
            .install_tree(owner, fields, None, hint, site)?
            .map(products::Return::Tree))
    }

    pub(super) fn tree_result(
        &mut self,
        f: &Definition,
        local: &Env,
        site: &Node,
    ) -> Check<Option<products::Return>> {
        let resolved = f
            .inferred
            .get()
            .and_then(|s| s.enum_result(f.params.len()))
            .or_else(|| {
                let ty = f.result.as_ref()?;
                let name = identifier(ty).ok()?;
                if let Some(owner) = self.closed_enum_annotation(ty) {
                    return Some((TreeFamily::Enum(owner), None));
                }
                let layout = self.attached.layouts.get(&name)?;
                layout
                    .recursive
                    .then_some((TreeFamily::Struct(layout.id), None))
            });
        let Some((owner, input)) = resolved else {
            return Ok(None);
        };
        if self.tree_arity(owner) != 0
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
            .tree_table(owner, None, Some(rows::TreePort::Result(f)), site)?
            .map(products::Return::Tree))
    }

    // An open comparison may postpone a definition's scheme. Only
    // a complete constructor application in result position can
    // establish this return convention before the first recursive use.
    pub(in super::super::super) fn recursive_constructor(
        &mut self,
        owner: TreeFamily,
        site: &Node,
    ) -> Check<()> {
        let Some(frame) = self.effects.tails.last() else {
            return Ok(());
        };
        let Target::Definition(body, _) = &frame.target else {
            return Ok(());
        };
        if !frame.transferable
            || frame.product_result.is_some()
            || !frame.returns.is_empty()
            || !tail_position(site, body, false)
        {
            return Ok(());
        }
        let mut candidates = frame.products.iter().filter_map(|name| {
            let Data::Variant(i, _) = frame.initial.get(name)? else {
                return None;
            };
            let tree = self.effects.trees.get(&self.effects.origin(*i))?;
            (tree.owner == owner).then_some(tree.clone())
        });
        let tree = match candidates.next() {
            Some(table) if candidates.all(|other| other.root == table.root) => Some(table),
            Some(_) => return Ok(()),
            None => self.tree_table(owner, None, None, site)?,
        };
        self.effects.tails.last_mut().unwrap().product_result = tree.map(products::Return::Tree);
        Ok(())
    }

    fn tree_arity(&self, owner: TreeFamily) -> usize {
        match owner {
            TreeFamily::Enum(id) => self.types.layout(id).0,
            TreeFamily::Struct(id) => self.attached.layout_by_id(id).unwrap().1.arity,
        }
    }

    pub(in super::super::super) fn tree_record_id(&self, value: &Data) -> Option<usize> {
        match value {
            Data::Record(Some(name), _) => {
                let layout = self.attached.layouts.get(name)?;
                layout.recursive.then_some(layout.id)
            }
            Data::Variant(slot, _) => {
                match self.effects.trees.get(&self.effects.origin(*slot))?.owner {
                    TreeFamily::Struct(id) => Some(id),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    // Both exits of a conditional must write the same recipe. A
    // polymorphic family can have many tables in a script, so select
    // the current instantiation once, before installing either exit.
    pub(in super::super) fn record_join(
        &mut self,
        left: &Data,
        right: &Data,
        site: &Node,
    ) -> Check<Option<Rc<Tree>>> {
        let Some(id) = self.tree_record_id(left) else {
            return Ok(None);
        };
        if self.tree_record_id(right) != Some(id) {
            return Ok(None);
        }
        let owner = TreeFamily::Struct(id);
        for arm in [left, right] {
            if let Data::Variant(i, _) = arm {
                return Ok(self.effects.trees.get(&self.effects.origin(*i)).cloned());
            }
        }
        if let Some(frame) = self.effects.tails.last()
            && let Some(products::Return::Tree(table)) = &frame.product_result
            && table.owner == owner
            && let Target::Definition(body, _) = &frame.target
            && tail_expression(site.clone(), body)
        {
            return Ok(Some(table.clone()));
        }
        self.tree_table(owner, None, None, site)
    }

    pub(super) fn enter_tree(
        &mut self,
        value: &mut Data,
        hint: Option<rows::TreePort<'_>>,
        site: &Node,
    ) -> Check<()> {
        let owner = match value {
            Data::Symbol(Tag::Enum(key), _) => TreeFamily::Enum(key.owner),
            Data::Record(Some(_), _) if let Some(id) = self.tree_record_id(value) => {
                TreeFamily::Struct(id)
            }
            Data::List(xs) if let Some(owner) = xs.owner() => owner,
            Data::Variant(..) => match self.enum_owner(value) {
                Some(owner) => TreeFamily::Enum(owner),
                None => return Ok(()),
            },
            _ => return Ok(()),
        };
        self.tree_table(owner, Some(value), hint, site)?;
        Ok(())
    }

    pub(super) fn reenter_tree(&mut self, index: usize, local: &mut Env, site: &Node) -> Check<()> {
        let frame = &self.effects.tails[index];
        let mut changes = Vec::new();
        let mut options = Vec::new();
        for name in &frame.products {
            let (slot, list) = match frame.initial.get(name) {
                Some(Data::Variant(i, _)) => (*i, false),
                Some(Data::Packed(xs)) => (xs.array, true),
                _ => continue,
            };
            let root = self.effects.origin(slot);
            let Some(tree) = self.effects.trees.get(&root) else {
                if !list
                    && !self.selected_symbol(frame.initial.get(name).unwrap())
                    && !matches!(local.get(name), Some(Data::Variant(i, _)) if self.effects.origin(*i) == root)
                {
                    options.push((name.clone(), slot));
                }
                continue;
            };
            match local.get(name) {
                Some(Data::Variant(i, _)) if !list && self.effects.origin(*i) == root => (),
                Some(Data::Packed(xs)) if list && self.effects.origin(xs.array) == root => (),
                _ => changes.push((name.clone(), tree.clone(), list)),
            }
        }
        // A plain option may arrive from another constructor table.
        // Repack into a fresh slot before any parallel move can run.
        for (name, slot) in options {
            let x = local
                .names
                .get_mut(&name)
                .ok_or_else(|| unsupported(site))?;
            let out = self.copy_closure(slot, site)?;
            self.assign_choice(out, x.clone(), site)?;
            *x = Data::Variant(
                out,
                match self.effects.tails[index].initial.get(&name) {
                    Some(Data::Variant(_, v)) => v.clone(),
                    _ => None,
                },
            );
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
        let element = if let Some(entry) = xs.entry {
            let root = self.effects.origin(xs.array);
            self.effects
                .trees
                .get(&root)
                .and_then(|tree| tree.pairs.iter().find(|p| p.entry == entry))
                .ok_or_else(|| unsupported(site))?
                .root
        } else {
            xs.array
        };
        let to = self.copy_closure(element, site)?;
        self.emit_control(Control::Closing(Closing::Index {
            array: xs.array,
            index,
            to,
        }));
        if xs.entry.is_some() {
            self.dispatch_variant(to, xs.origin.clone(), site, |_, value| Ok(value))
        } else {
            Ok(Data::Variant(to, xs.origin.clone()))
        }
    }
}

impl Tree {
    pub(in super::super) fn port(&self, d: &mut Driver<'_>) -> Port {
        let slot = d.opaque(Kind::Closure);
        d.effects.origins.insert(slot, self.root);
        Port::Variant(slot)
    }

    pub(in super::super) fn pack(
        &self,
        d: &mut Driver<'_>,
        result: Data,
        site: &Node,
    ) -> Check<Port> {
        Ok(Port::Variant(Pack::new(self, None, site).node(d, &result)?))
    }
}

// The borrowed input keeps all Rc identities live for this pack. A
// shared subtree is encoded once even if reached through many paths.
struct Pack<'a> {
    tree: &'a Tree,
    cases: Option<&'a mut Vec<escape::Alternative>>,
    shared: HashMap<(usize, *const ()), usize>,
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
        let layout = if let Some(entry) = xs.entry {
            let pair = self
                .tree
                .pairs
                .iter()
                .find(|p| p.entry == entry)
                .ok_or_else(|| unsupported(self.site))?;
            xs.iter()
                .map(|v| self.pair(d, pair, v).map(Source::Cell))
                .collect::<Check<_>>()?
        } else {
            xs.iter()
                .map(|v| self.node(d, v).map(Source::Cell))
                .collect::<Check<_>>()?
        };
        let array = d.opaque(Kind::Closure);
        d.effects.origins.insert(array, self.tree.root);
        d.emit_control(Control::Closing(Closing::Pack { layout, to: array }));
        let lo = d.slot(Expr::Literal(Value::Num(0.into())));
        let hi = d.slot(Expr::Literal(Value::Num(xs.len().into())));
        Ok(Rc::new(lists::Packed {
            owner,
            entry: xs.entry,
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
        let (tag, arg, id) = match (self.tree.owner, x) {
            (TreeFamily::Enum(owner), Data::Symbol(Tag::Enum(key), arg)) if key.owner == owner => (
                key.tag,
                arg.as_deref(),
                arg.as_ref()
                    .map_or(std::ptr::null(), |a| Rc::as_ptr(a).cast()),
            ),
            (TreeFamily::Struct(id), Data::Record(Some(_), fields))
                if d.tree_record_id(x) == Some(id) =>
            {
                (0, Some(x), Rc::as_ptr(fields).cast())
            }
            (_, Data::Record(..) | Data::Symbol(..)) => return Err(mismatch(self.site)),
            _ => return Err(unsupported(self.site)),
        };
        if let Some(slot) = self.shared.get(&(tag, id)) {
            return Ok(*slot);
        }
        let recipe = &self.tree.recipes[tag];
        if matches!(recipe.payload, Payload::Function) {
            if !arg.is_some_and(Data::callable) {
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
            self.shared.insert((tag, id), slot);
            return Ok(slot);
        }
        self.stage(d, &recipe.payload, arg, recipe.first)?;
        let to = d.opaque(Kind::Closure);
        d.effects.origins.insert(to, self.tree.root);
        d.emit_control(Control::Closing(Closing::Make {
            tag: recipe.tag,
            to,
        }));
        self.shared.insert((tag, id), to);
        Ok(to)
    }
}
