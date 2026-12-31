//! §2.4, §5. An act or an error belongs to the module that declares it.
//! Its name is a path to its operations, so it hides no value of the same
//! spelling. Exports and imports keep such a name in brackets.
use super::*;

/// The declaration that a spelling denotes in one module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in super::super) enum Slot {
    /// The key of the declaration.
    Known(String),
    Ambiguous,
    /// A nearer module hides the path.
    Hidden,
}

impl Slot {
    /// An ambiguous spelling still denotes an effect.
    pub fn is_effect(&self) -> bool {
        !matches!(self, Self::Hidden)
    }
}

/// Every spelling of an effect, by the module that sees it.
#[derive(Debug, Default)]
pub(in super::super) struct Names {
    // Keyed by spelling first, as most names belong to no module.
    slots: NameMap<rustc_hash::FxHashMap<Node, Slot>>,
    // The module around each file. Their syntax trees are separate.
    outer: rustc_hash::FxHashMap<Node, Node>,
    // Band identity is the loaded root scope, not its spelling or realm
    // label. Every source tree of a band shares that identity.
    bands: rustc_hash::FxHashMap<Node, usize>,
}

impl Names {
    pub fn band(&self, site: &Node) -> Option<usize> {
        self.bands.get(&site.ancestors().last()?).copied()
    }

    pub fn slot(&self, name: &str, site: &Node) -> Option<&Slot> {
        let owners = self.slots.get(name)?;
        let mut site = site.clone();
        loop {
            let mut last = None;
            for node in site.ancestors() {
                if let Some(slot) = owners.get(&node) {
                    return Some(slot);
                }
                last = Some(node);
            }
            site = self.outer.get(&last?)?.clone();
        }
    }

    /// Whether the spelling denotes an effect, even an ambiguous one.
    pub fn names(&self, name: &str, site: &Node) -> bool {
        self.slot(name, site).is_some_and(Slot::is_effect)
    }
}

pub(super) struct Effect {
    /// The path from the entry, for a declaration in a child module. An
    /// act takes its own name instead when no other effect has it.
    path: Option<String>,
    pub(super) error: bool,
}

pub(super) fn path(mut head: String, tails: &[Node]) -> Result<String, Diagnostic> {
    for tail in tails {
        head.push_str("::");
        head.push_str(&identifier(tail)?);
    }
    Ok(head)
}

pub(super) fn bracketed(name: &str) -> String {
    format!("[{name}]")
}

/// The written name of an export, and whether it names an effect.
pub(super) fn spelling(name: &str) -> (&str, bool) {
    let inner = name.strip_prefix('[').and_then(|n| n.strip_suffix(']'));
    (inner.unwrap_or(name), inner.is_some())
}

impl Link {
    pub fn effect_names(&self) -> Rc<effects::Names> {
        self.effect_names.clone()
    }

    /// The key of an act or an error of a module, and the name that a type
    /// shows. The entry keeps the written name, which its modules also see.
    pub fn effect(&self, position: usize) -> Option<(String, &str)> {
        let key = self.at(position).key();
        let path = self.effects.get(&key)?.path.as_deref()?;
        Some((key, path))
    }

    pub(super) fn declare_effect(&mut self, position: usize) -> Result<(), Diagnostic> {
        let item = &self.items[position];
        let at = self.at(position);
        let child = self.scopes[self.owners[position]].parent.is_some()
            || self.scopes[self.owners[position]].band_name.is_some();
        let path = if child {
            at.qualified_name(&identifier(&head(item)?)?, false)
        } else {
            None
        };
        let error = item.kind() == K::ErrorDeclaration;
        let key = at.key();
        self.effects.insert(key, Effect { path, error });
        Ok(())
    }

    // The catalog registers a declaration of the entry by its name.
    fn effect_slot(&self, position: usize) -> Result<Slot, Diagnostic> {
        Ok(Slot::Known(match self.effect(position) {
            Some((key, _)) => key,
            None => identifier(&head(&self.items[position])?)?,
        }))
    }

    fn effect_choice(&self, mut keys: impl Iterator<Item = String>) -> Option<Slot> {
        let first = keys.next()?;
        if keys.next().is_some() {
            return Some(Slot::Ambiguous);
        }
        self.effect_key(&first)
    }

    pub(super) fn bundled_act(&mut self, key: String) {
        self.effects.insert(
            key,
            Effect {
                path: None,
                error: false,
            },
        );
    }

    fn effect_key(&self, key: &str) -> Option<Slot> {
        self.effects.get(key)?;
        // Source declarations have a position in this link. A bundled
        // act has already been installed under its qualified key.
        match key.strip_prefix('@') {
            Some(index) => self.effect_slot(index.parse().ok()?).ok(),
            None => Some(Slot::Known(key.to_owned())),
        }
    }

    pub(super) fn collect_effect_names(&mut self) -> Result<(), Diagnostic> {
        if self.effects.is_empty() {
            return Ok(());
        }
        self.shorten_paths();
        let mut names = Names::default();
        for (id, frame) in self.scopes.iter().enumerate() {
            let Some(site) = &frame.type_scope_root else {
                continue;
            };
            if let Some(band) = frame.band
                && let Some(root) = site.ancestors().last()
            {
                names.bands.insert(root, band);
            }
            let parent = frame
                .parent
                .and_then(|i| self.scopes[i].type_scope_root.as_ref());
            if let Some(parent) = parent
                && site.parent().is_none()
            {
                names.outer.insert(site.clone(), parent.clone());
            }
            let mut found = Vec::new();
            for spelled in frame.imports.spellings() {
                let (name, true) = spelling(spelled) else {
                    continue;
                };
                if frame.effects.contains_key(name) {
                    continue;
                }
                match frame.imports.lookup(spelled, site) {
                    Ok(Some(key)) => {
                        found.extend(self.effect_key(key).map(|slot| (name.to_owned(), slot)));
                    }
                    Ok(None) => (),
                    Err(_) => found.push((name.to_owned(), Slot::Ambiguous)),
                }
            }
            for (name, &position) in &frame.effects {
                found.push((name.clone(), self.effect_slot(position)?));
            }
            for (name, &(child, _)) in &frame.children {
                self.effect_paths(id, child, name.clone(), &mut found);
            }
            for (name, slot) in found {
                let owners = names.slots.entry(name).or_default();
                owners.insert(site.clone(), slot);
            }
            // A nearer module hides the paths through an outer one.
            if frame.parent.is_some() {
                for (name, owners) in names.slots.iter_mut() {
                    if let Some((head, _)) = name.split_once("::")
                        && frame.children.contains_key(head)
                    {
                        owners.entry(site.clone()).or_insert(Slot::Hidden);
                    }
                }
            }
        }
        self.effect_names = Rc::new(names);
        Ok(())
    }

    fn shorten_paths(&mut self) {
        let mut acts = HashMap::<&str, Vec<usize>>::new();
        for (name, &position) in self.scopes.iter().flat_map(|scope| &scope.effects) {
            acts.entry(name).or_default().push(position);
        }
        for (name, positions) in acts {
            if let [position] = positions[..]
                && self.items[position].kind() == K::ActDeclaration
                && let Some(effect) = self.effects.get_mut(&format!("@{position}"))
                && let Some(path) = &mut effect.path
            {
                *path = name.to_owned();
            }
        }
    }

    fn effect_paths(
        &self,
        reader: usize,
        scope: usize,
        path: String,
        found: &mut Vec<(String, Slot)>,
    ) {
        for exported in self.exported_names(scope) {
            let (name, true) = spelling(exported) else {
                continue;
            };
            let keys = self.origins(scope, exported, reader).map(|o| o.key);
            if let Some(slot) = self.effect_choice(keys) {
                found.push((format!("{path}::{name}"), slot));
            }
        }
        for (name, &(child, exported)) in &self.scopes[scope].children {
            if exported {
                self.effect_paths(reader, child, format!("{path}::{name}"), found);
            }
        }
    }

    // An error is also the type of its values. An act is not a type.
    pub(super) fn names_error(&self, name: &str, site: &Node) -> bool {
        let Some(Slot::Known(slot)) = self.effect_names.slot(name, site) else {
            return false;
        };
        if let Some(effect) = self.effects.get(slot) {
            return effect.error;
        }
        let mut roots = self.scopes.iter().filter(|scope| scope.parent.is_none());
        roots
            .find_map(|scope| scope.effects.get(slot))
            .is_some_and(|&i| self.items[i].kind() == K::ErrorDeclaration)
    }
}

/// The node that holds the name.
pub(super) fn head(item: &Node) -> Result<Node, Diagnostic> {
    if item.kind() == K::ActDeclaration {
        item.first_child().ok_or_else(|| unsupported(item))
    } else {
        Ok(item.clone())
    }
}
