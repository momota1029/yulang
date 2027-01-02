//! §2.2–4. A use forwards an existing declaration key. Compute the
//! reachable origins first, then validate imports in source order.
//! In particular a cycle of globs cannot create its own declaration.
use super::*;
use std::collections::VecDeque;

impl At<'_> {
    /// Complete a qualified value in exactly the reader's namespace.
    /// Repeated re-exports of one origin count once. Ambiguity is local
    /// to each name and does not suppress the rest of the candidates.
    pub fn members(self, head: &Node, rest: &[Node]) -> Vec<String> {
        let Ok(scope) = self.path_namespace(head, rest) else {
            return Vec::new();
        };
        let reader = self.link.owners[self.position];
        let frame = &self.link.scopes[scope];
        let mut names: Vec<_> = frame
            .exported
            .keys()
            .chain(frame.aliases.0.keys())
            .filter(|name| {
                let mut origins = self.link.origins(scope, name, reader);
                origins.next().is_some_and(|o| !types::is_key(&o.key)) && origins.next().is_none()
            })
            .map(|name| effects::spelling(name).0.to_owned())
            .collect();
        names.sort_unstable();
        names.dedup();
        names
    }
}

#[derive(Clone)]
pub(super) struct Pending {
    pub owner: usize,
    pub before: usize,
    pub node: Node,
}

pub(super) fn visibility(node: &Node) -> Option<bool> {
    green_visibility(&node.green())
}

/// §2.2. Whether a declaration leaves its band, or None if only its own
/// module sees it. One without a keyword is `our`. A `use` takes its
/// names by `visibility` instead, and so does a `cast` (§2.4, §6.5).
pub(super) fn declared(node: &Node) -> Option<bool> {
    let private = super::super::spellings(&node.green()).any(|(kind, _)| kind == K::MyKw);
    (!private).then(|| visibility(node) == Some(true))
}

fn green_visibility(header: &rowan::GreenNodeData) -> Option<bool> {
    super::super::spellings(header).find_map(|(kind, _)| match kind {
        K::OurKw => Some(false),
        K::PubKw => Some(true),
        _ => None,
    })
}

type Order = (usize, usize, usize);
#[derive(Clone)]
pub(super) struct Origin {
    pub(super) key: String,
    pub(super) position: Option<usize>,
    private: Option<usize>,
}

struct Alias {
    first: Order,
    wide: bool,
    origin: Origin,
}

// Keep distinct candidates through a glob. Ambiguity is observable
// only at a named use or a reference, after filtering private origins.
#[derive(Default)]
pub(super) struct Aliases(HashMap<String, HashMap<String, Alias>>);

#[derive(Clone)]
struct Import {
    site: Pending,
    from: usize,
    glob: Option<HashSet<String>>,
    named: Vec<(String, String)>,
    // The same names as those of effects. Either can be missing.
    effects: Vec<(String, String)>,
    wide: Option<bool>,
}

impl Link {
    pub(super) fn resolve_imports(
        &mut self,
        lib: &Prelude,
        pending: Vec<Pending>,
    ) -> Result<(), Diagnostic> {
        if pending.is_empty() {
            return Ok(());
        }
        let original = self.scopes.len();
        let mut uses = Vec::new();
        let mut lexical = HashMap::new();
        let mut libraries = HashMap::new();
        let mut unopened = Vec::new();
        // A module merges with the companion of the enum that it names.
        let mut both = Vec::new();
        let keys = super::super::script::result_members::member_keys(&self.headers, &self.bands)?;
        for site in pending {
            let node = site.node.clone();
            let owner = site.owner;
            if !keys.is_empty()
                && !self.band_targets.contains_key(&node)
                && visibility(&node).is_none()
                && let Ok(request) = imports::Request::parse(&node)
                && let [name] = request.names.as_slice()
                && keys.contains_key(name)
                && self
                    .lexical_module(self.import_start(owner, &node), name)
                    .is_none()
                && self.result_imports.entry(owner).or_default().companion(
                    lib,
                    &node,
                    &keys,
                    &self.bands,
                )?
            {
                continue;
            }
            match self.prepare(lib, site, &mut libraries, &mut lexical) {
                Ok(Some(import)) => {
                    if import.glob.is_some() {
                        both.push((owner, node));
                    }
                    uses.push(import);
                }
                Ok(None) => (),
                Err(e) if matches!(e.cause, Cause::Unknown(_)) && self.can_open_enum(&node) => {
                    unopened.push((owner, node, e));
                }
                Err(e) => return Err(self.locate(&node, e)),
            }
        }
        // A bare "pub use x as y" can name an earlier private import.
        // Only such scopes need a lexical table distinct from their exports.
        let count = uses.len();
        if !lexical.is_empty() {
            for i in 0..count {
                if let Some(&scope) = lexical.get(&uses[i].site.owner) {
                    let mut local = uses[i].clone();
                    local.site.owner = scope;
                    local.wide = Some(false);
                    uses.push(local);
                }
            }
        }
        if uses.iter().any(|u| u.wide.is_some()) {
            self.forward(&uses);
        }
        self.cast_imports = uses[..count]
            .iter()
            .filter(|u| u.glob.is_some() && u.from < original)
            .map(|u| conversions::Import {
                owner: u.site.owner,
                from: u.from,
                again: u.wide,
                site: u.site.node.clone(),
            })
            .collect();
        for import in uses.into_iter().take(count) {
            let site = import.site.node.clone();
            self.install(lib, import)
                .map_err(|e| self.locate(&site, e))?;
        }
        self.scopes.truncate(original);
        for (owner, node) in both {
            if self.can_open_enum(&node) {
                self.open_linked_enum(owner, &node)
                    .map_err(|e| self.locate(&node, e))?;
            }
        }
        for (owner, node, error) in unopened {
            if !self
                .open_enum(lib, owner, &node)
                .map_err(|e| self.locate(&node, e))?
            {
                return Err(self.locate(&node, error));
            }
        }
        Ok(())
    }

    fn open_headers(&mut self, lib: &Prelude, path: &str) -> Result<bool, Diagnostic> {
        let start = self.preamble.declarations.len();
        if !self.preamble.open(lib, path)? {
            return Ok(false);
        }
        // Constructors also need a lexical key in the linked stream.
        for item in &self.preamble.declarations[start..] {
            if item.kind() == K::StructDeclaration {
                let name = identifier(item)?;
                let key = format!("{path}::{name}");
                self.scopes[0]
                    .imports
                    .open(lib, name.clone(), key.clone())?;
                self.structures
                    .insert(key, StructureDeclaration::read(item, name));
            }
        }
        Ok(true)
    }

    // Bundled exports use fully qualified keys. A lexical import of a
    // parent's binding has a single source with the original private owner.
    fn source_scope(&mut self, names: impl IntoIterator<Item = (String, Origin)>) -> usize {
        let id = self.scopes.len();
        let mut frame = Scope::default();
        for (name, origin) in names {
            frame.aliases.0.entry(name).or_default().insert(
                origin.key.clone(),
                Alias {
                    origin,
                    first: (0, 0, 0),
                    wide: true,
                },
            );
        }
        self.scopes.push(frame);
        id
    }

    fn prepare(
        &mut self,
        lib: &Prelude,
        site: Pending,
        libraries: &mut HashMap<&'static str, usize>,
        lexical: &mut HashMap<usize, usize>,
    ) -> Result<Option<Import>, Diagnostic> {
        let node = &site.node;
        let request = imports::Request::parse(node)?;
        let start = self.import_start(site.owner, node);
        let wide = visibility(node);
        // §2.3–4. Select the lexical root before trying a bundled path,
        // just as for a qualified reference. An invisible or missing
        // descendant of that root does not cause a fallback to the library.
        let target = self.band_targets.get(node).copied();
        let allow_library = target.is_none()
            && file_import(node).is_none()
            && request
                .names
                .first()
                .is_none_or(|name| self.lexical_module(start, name).is_none());
        // The entry and bundled programs are roots. Either may depend
        // on the shared declaration preamble. Child files cannot open it.
        let preamble = allow_library && self.scopes[site.owner].parent.is_none() && wide.is_none();
        // §2.4, §8.5. Reopening an implicit role keeps its identity.
        // A named import, unlike the implicit glob, conflicts with a
        // same-named local role. Roles never enter the value namespace.
        if preamble
            && let Some(module) = request.role_module()
            && lib.already_open(&request.names.join("::"))
        {
            if let Some(glob) = &request.glob
                && glob.first_child().is_some()
            {
                return Err(unsupported(glob));
            }
            let source = lib.bundled(module)?;
            imports::named_imports(node, request.single, request.end, |name, alias| {
                // A different spelling would need a role alias in the catalog.
                if alias.is_some() {
                    return Err(unsupported(node));
                }
                if !source.children().any(|role| {
                    role.kind() == K::RoleDeclaration
                        && tokens(&role).any(|t| t.kind() == K::PubKw)
                        && role
                            .first_child()
                            .is_some_and(|head| identifier(&head).as_ref() == Ok(&name))
                }) {
                    return Err(error(node, Cause::Unknown(name)));
                }
                self.preamble.named_roles.push(name);
                Ok(())
            })?;
            return Ok(None);
        }
        if preamble
            && request.glob.is_some()
            && request
                .end
                .as_ref()
                .is_some_and(|g| g.first_child().is_none())
            && self.open_headers(lib, &request.names.join("::"))?
        {
            return Ok(None);
        }
        let from = if let Some(root) = target {
            self.band_namespace(site.owner, root, &request.names, node)?
        } else if preamble
            && let Some(module) = request.program()
            && let Some(&id) = self.programs.get(&module)
        {
            id
        } else if allow_library
            && let Some(path) = request.reference_names(node)
            && lib.reference_export(&path, "ref")
        {
            self.imported_reference = true;
            self.source_scope([(
                "ref".into(),
                Origin {
                    key: super::super::prelude::REFERENCE_KEY.into(),
                    position: None,
                    private: None,
                },
            )])
        } else if allow_library && let Some((path, module)) = request.library() {
            if let Some(&id) = libraries.get(path) {
                id
            } else {
                self.libraries.insert(path);
                let mut keys = imports::library_declarations(lib, path, module, |item, key| {
                    self.structures
                        .insert(key.into(), StructureDeclaration::read(item, key.into()));
                })?;
                // Parse handlers are installed privately even for a
                // pattern with no imports. Only an actual use brings
                // the public act into the corresponding lexical scope.
                if matches!(module, super::super::prelude::Module::Parse) {
                    let source = lib.bundled(module)?;
                    for act in source.children().filter(|n| n.kind() == K::ActDeclaration) {
                        if tokens(&act).any(|t| t.kind() == K::PubKw) {
                            let name = identifier(&effects::head(&act)?)?;
                            let key = format!("{path}::{name}");
                            self.bundled_act(key.clone());
                            keys.insert(effects::bracketed(&name), key);
                        }
                    }
                }
                let id = self.source_scope(keys.into_iter().map(|(name, key)| {
                    (
                        name,
                        Origin {
                            key,
                            position: None,
                            private: None,
                        },
                    )
                }));
                libraries.insert(path, id);
                id
            }
        } else if allow_library
            && request.glob.is_some()
            && request
                .end
                .as_ref()
                .is_some_and(|n| n.first_child().is_none())
            && (lib.already_open(&request.names.join("::"))
                || request.names == ["std", "control", "flow"]
                || request.names == ["std", "control", "junction"]
                || request.names == ["std", "data", "fold"])
        {
            return Ok(None);
        } else if request.names.is_empty() && start != site.owner {
            // A direct import from the root sees only exported names.
            // Do not search a child's lexical imports for a missing item.
            start
        } else if request.names.is_empty()
            && let Some(name) = &request.single
        {
            let mut scope = Some(site.owner);
            loop {
                let Some(id) = scope else {
                    break *lexical.entry(site.owner).or_insert_with(|| {
                        let i = self.scopes.len();
                        self.scopes.push(Scope {
                            band: self.scopes[site.owner].band,
                            parent: Some(site.owner),
                            ..Scope::default()
                        });
                        i
                    });
                };
                let frame = &self.scopes[id];
                let origin = |name: String, key, index| {
                    let private = (frame.exported.get(&name) != Some(&index)).then_some(id);
                    let position = Some(index);
                    let origin = Origin {
                        key,
                        position,
                        private,
                    };
                    (name, origin)
                };
                let value = frame.local.get(name).map(|ids| {
                    let k = ids.partition_point(|local| local.position < site.before);
                    let local = &ids[k.saturating_sub(1)];
                    origin(name.clone(), local.key.clone(), local.position)
                });
                let effect = frame
                    .effects
                    .get(name)
                    .map(|&index| origin(effects::bracketed(name), self.at(index).key(), index));
                if value.is_some() || effect.is_some() {
                    break self.source_scope(value.into_iter().chain(effect));
                }
                scope = frame.parent;
            }
        } else {
            self.namespace(start, &request.names, node)?
        };
        if wide.is_none()
            && request.glob.is_none()
            && let Some(name) = &request.single
            && let Some(&(child, true)) = self.scopes[from].children.get(name)
            && (!self.crosses_band(from, site.owner) || self.scopes[child].external)
            && self.scopes[child].manuscript.is_some()
        {
            let alias = imports::alias_name(name.clone(), request.end)?;
            if let Some((other, _)) = self.scopes[site.owner]
                .children
                .insert(alias.clone(), (child, false))
                && other != child
            {
                return Err(error(node, Cause::Duplicate(alias)));
            }
            return Ok(None);
        }
        let glob = request.glob.as_ref().map(imports::exclusions).transpose()?;
        let mut named = Vec::new();
        imports::named_imports(node, request.single, request.end, |name, alias| {
            let target = imports::alias_name(name.clone(), alias)?;
            named.push((name, target));
            Ok(())
        })?;
        let effects = named
            .iter()
            .map(|(name, alias)| (effects::bracketed(name), effects::bracketed(alias)))
            .collect();
        Ok(Some(Import {
            site,
            from,
            glob,
            named,
            effects,
            wide,
        }))
    }

    /// Export a declaration that has no position under its own key.
    pub(super) fn export_type(&mut self, scope: usize, name: String, key: String, wide: bool) {
        let alias = Alias {
            first: (0, 0, 0),
            wide,
            origin: Origin {
                key: key.clone(),
                position: None,
                private: None,
            },
        };
        let choices = self.scopes[scope].aliases.0.entry(name).or_default();
        choices.insert(key, alias);
    }

    fn visible_origin(&self, origin: &Origin, mut owner: usize) -> bool {
        let Some(limit) = origin.private else {
            return true;
        };
        while owner != limit {
            let Some(parent) = self.scopes[owner].parent else {
                return false;
            };
            owner = parent;
        }
        true
    }

    pub(super) fn exported_names(&self, scope: usize) -> impl Iterator<Item = &String> {
        let frame = &self.scopes[scope];
        frame.exported.keys().chain(frame.aliases.0.keys())
    }

    fn wide_declaration(&self, i: usize) -> bool {
        // A binding keeps its keyword in the header, every other
        // declaration on the item itself.
        let item = &self.items[i];
        let head = match item.kind() {
            K::BindingStatement => item.first_child(),
            _ => None,
        };
        visibility(head.as_ref().unwrap_or(item)) == Some(true)
    }

    pub(super) fn origins(
        &self,
        scope: usize,
        name: &str,
        reader: usize,
    ) -> impl Iterator<Item = Origin> + '_ {
        let frame = &self.scopes[scope];
        let external = self.crosses_band(scope, reader);
        let direct = frame.exported.get(name).and_then(|&i| {
            let key = self.at(i).binding_key(name);
            (!external || self.wide_declaration(i) || self.widened.contains(&key)).then_some(
                Origin {
                    key,
                    position: Some(i),
                    private: None,
                },
            )
        });
        direct.into_iter().chain(
            frame
                .aliases
                .0
                .get(name)
                .into_iter()
                .flat_map(|m| m.values())
                .filter(move |a| (!external || a.wide) && self.visible_origin(&a.origin, reader))
                .map(|a| a.origin.clone()),
        )
    }

    fn exports(&self, scope: usize, reader: usize, name: &str) -> bool {
        self.origins(scope, name, reader).next().is_some()
    }

    pub(super) fn export_key(
        &self,
        scope: usize,
        reader: usize,
        name: &str,
        site: &Node,
    ) -> Result<String, Diagnostic> {
        Ok(self.export_origin(scope, reader, name, site)?.key)
    }

    pub(super) fn export_origin(
        &self,
        scope: usize,
        reader: usize,
        name: &str,
        site: &Node,
    ) -> Result<Origin, Diagnostic> {
        let mut choices = self.origins(scope, name, reader);
        let origin = choices
            .next()
            .ok_or_else(|| error(site, Cause::Unknown(name.into())))?;
        if choices.next().is_some() {
            return Err(error(site, Cause::Ambiguous(name.into())));
        }
        Ok(origin)
    }

    fn install(&mut self, lib: &Prelude, import: Import) -> Result<(), Diagnostic> {
        let Import {
            site,
            from,
            glob,
            named,
            effects,
            wide,
        } = import;
        let owner = site.owner;
        for ((name, alias), (effect, effect_alias)) in named.into_iter().zip(effects) {
            let value = self.export_key(from, owner, &name, &site.node);
            let effect = if self.exports(from, owner, &effect) {
                // The spelling without the brackets is the written one.
                let key = self.export_key(from, owner, &effect, &site.node);
                Some(key.map_err(|_| error(&site.node, Cause::Ambiguous(name)))?)
            } else {
                None
            };
            let absent = matches!(&value, Err(e) if matches!(e.cause, Cause::Unknown(_)));
            let value = if absent && effect.is_some() {
                None
            } else {
                Some(value?)
            };
            for (alias, key) in [(effect_alias, effect), (alias, value)] {
                if let Some(key) = key {
                    self.bind_import(owner, wide, alias, key, &site.node)?;
                }
            }
        }
        if let Some(excluded) = glob {
            self.install_glob(lib, owner, from, &excluded)?;
        }
        Ok(())
    }

    fn bind_import(
        &mut self,
        owner: usize,
        wide: Option<bool>,
        alias: String,
        key: String,
        site: &Node,
    ) -> Result<(), Diagnostic> {
        if let Some(wide) = wide
            && let Some(&slot) = self.scopes[owner].exported.get(&alias)
            && self.at(slot).binding_key(&alias) == key
        {
            if wide {
                self.widened.insert(key);
            }
            return Ok(());
        }
        self.scopes[owner].imports.bind(site, alias, key)
    }

    pub(super) fn install_glob(
        &mut self,
        lib: &Prelude,
        owner: usize,
        from: usize,
        excluded: &HashSet<String>,
    ) -> Result<(), Diagnostic> {
        let frame = &self.scopes[from];
        let mut keys = Vec::new();
        for name in frame.exported.keys().chain(frame.aliases.0.keys()) {
            if !excluded.contains(effects::spelling(name).0) {
                keys.extend(
                    self.origins(from, name, owner)
                        .map(|o| (name.clone(), o.key)),
                );
            }
        }
        for (name, key) in keys {
            self.scopes[owner].imports.open(lib, name, key)?;
        }
        Ok(())
    }

    // Index the listeners by source and name. Only the first arrival
    // of a (scope, name, origin) propagates within a band. A widening
    // to pub must also reach consumers in other bands.
    fn forward(&mut self, uses: &[Import]) {
        let mut glob = HashMap::<usize, Vec<usize>>::new();
        let mut named = HashMap::<usize, HashMap<&str, Vec<(usize, usize, &str)>>>::new();
        let mut explicit = HashSet::new();
        for (i, u) in uses.iter().enumerate() {
            if u.wide.is_none() {
                continue;
            }
            if u.glob.is_some() {
                glob.entry(u.from).or_default().push(i);
            }
            for (j, (name, alias)) in u.named.iter().chain(&u.effects).enumerate() {
                named
                    .entry(u.from)
                    .or_default()
                    .entry(name)
                    .or_default()
                    .push((i, j, alias));
                explicit.insert((u.site.owner, alias.as_str()));
            }
        }
        let mut queue = VecDeque::new();
        for (from, frame) in self.scopes.iter().enumerate() {
            let all = glob.contains_key(&from);
            let selected = named.get(&from);
            if !all && selected.is_none() {
                continue;
            }
            for name in frame.exported.keys().chain(frame.aliases.0.keys()) {
                if !all && !selected.unwrap().contains_key(name.as_str()) {
                    continue;
                }
                if let Some(&i) = frame.exported.get(name) {
                    queue.push_back((
                        from,
                        name.clone(),
                        self.wide_declaration(i),
                        Origin {
                            key: self.at(i).binding_key(name),
                            position: Some(i),
                            private: None,
                        },
                    ));
                } else {
                    for alias in frame.aliases.0[name].values() {
                        queue.push_back((from, name.clone(), alias.wide, alias.origin.clone()));
                    }
                }
            }
        }
        while let Some((from, name, public, origin)) = queue.pop_front() {
            let mut send = |i: usize, j: usize, alias: &str| {
                let u = &uses[i];
                let owner = u.site.owner;
                let (written, effect) = effects::spelling(alias);
                let frame = &self.scopes[owner];
                if !public && self.crosses_band(from, owner) || !self.visible_origin(&origin, owner)
                {
                    return;
                }
                // `our x; pub use x` widens the declaration itself. A
                // downstream re-export must learn this before install().
                if u.wide == Some(true)
                    && origin.private.is_none()
                    && let Some(&slot) = frame.exported.get(alias)
                    && Some(slot) == origin.position
                    && self.at(slot).binding_key(alias) == origin.key
                    && self.widened.insert(origin.key.clone())
                {
                    queue.push_back((owner, alias.to_owned(), true, origin.clone()));
                }
                if !effect
                    && (frame.local.contains_key(alias)
                        || frame.enums.contains_key(alias)
                        || frame.types.contains(alias))
                    || effect && frame.effects.contains_key(written)
                {
                    return;
                }
                let wide = u.wide.unwrap();
                let first = (u.site.before, i, j);
                let targets = self.scopes[owner]
                    .aliases
                    .0
                    .entry(alias.into())
                    .or_default();
                if let Some(existing) = targets.get_mut(&origin.key) {
                    if wide && !existing.wide {
                        queue.push_back((owner, alias.to_owned(), true, origin.clone()));
                    }
                    existing.wide |= wide;
                    existing.first = existing.first.min(first);
                } else {
                    targets.insert(
                        origin.key.clone(),
                        Alias {
                            first,
                            wide,
                            origin: origin.clone(),
                        },
                    );
                    queue.push_back((owner, alias.to_owned(), wide, origin.clone()));
                }
            };
            if let Some(routes) = named.get(&from).and_then(|m| m.get(name.as_str())) {
                for &(i, j, alias) in routes {
                    send(i, j, alias);
                }
            }
            for &i in glob.get(&from).into_iter().flatten() {
                let u = &uses[i];
                if !explicit.contains(&(u.site.owner, name.as_str()))
                    && let Some(excluded) = &u.glob
                    && !excluded.contains(effects::spelling(&name).0)
                {
                    send(i, 0, &name);
                }
            }
        }
    }

    // Inspecting an entry also shows our names and its direct children.
    // A consumer in another band needs a pub path all the way to the root.
    fn external_path(&self, mut owner: usize) -> bool {
        while owner != 0 {
            let frame = &self.scopes[owner];
            if !frame.external {
                return false;
            }
            let Some(parent) = frame.parent else {
                return false;
            };
            owner = parent;
        }
        true
    }

    // A file in the same band may be mounted under an inline module.
    // Use that mounted path rather than reconstructing it from filenames.
    #[cfg(not(target_family = "wasm"))]
    pub(in super::super) fn documentation_prefix(
        &self,
        root: &super::Node,
        private: bool,
    ) -> Option<String> {
        let owner = self
            .scopes
            .iter()
            .position(|s| s.type_scope_root.as_ref() == Some(root))?;
        if self.scopes[owner].band != self.scopes[0].band
            || (!private && !self.external_path(owner))
        {
            return None;
        }
        self.qualified_name(owner, "", false)
    }

    pub(in super::super) fn external_value(&self, position: usize, key: &str) -> bool {
        (self.widened.contains(key)
            || binding_header(&self.items[position].green()).and_then(green_visibility)
                == Some(true))
            && self.external_path(self.owners[position])
    }

    pub(in super::super) fn public_aliases(
        &self,
        external: &mut HashSet<String>,
    ) -> Vec<(usize, String, String)> {
        let mut entries = Vec::new();
        for (owner, frame) in self.scopes.iter().enumerate() {
            if owner != 0 && frame.segment.is_none() {
                continue;
            }
            for (name, choices) in &frame.aliases.0 {
                let mut visible = choices.values().filter(|a| a.origin.private.is_none());
                if let Some(alias) = visible.next()
                    && visible.next().is_none()
                    && !self.structures.contains_key(&alias.origin.key)
                    && !self.enums.contains_key(&alias.origin.key)
                    && !self.effects.contains_key(&alias.origin.key)
                    && !types::is_key(&alias.origin.key)
                    && alias.origin.key != super::super::prelude::REFERENCE_KEY
                    && let Some(label) = self.qualified_name(owner, name, true)
                {
                    if alias.wide && self.external_path(owner) {
                        external.insert(label.clone());
                    }
                    entries.push((alias.first, label, alias.origin.key.clone()));
                }
            }
        }
        entries.sort_unstable();
        entries
            .into_iter()
            .map(|(order, label, key)| (order.0, label, key))
            .collect()
    }
}
