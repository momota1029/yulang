use super::{
    Cause, Diagnostic, K, Node, children, error, identifier, identifier_text, one, tokens,
    unsupported,
};
use super::{acts::Act, fields::Structure};
use crate::effect::nominal::{Decl, Key};
use std::{
    collections::{HashMap, HashSet},
    sync::Arc,
};

#[derive(Default)]
pub(super) struct Scope {
    // The bundled file module imports the nominal path type privately.
    pub(super) path_layout: Option<usize>,
    pub(super) aliases: super::aliases::Aliases,
    parent: Option<Arc<Scope>>,
    types: Vec<Arc<Definition>>,
    owners: HashMap<String, usize>,
    // Names with distinct imported candidates. An error only when used.
    ambiguous: HashSet<String>,
    pub(super) acts: HashMap<String, Act>,
    pub(super) structures: HashMap<String, Structure>,
    // None means two distinct glob candidates. Ambiguity is reported
    // when the name is used, never while importing the module.
    open: HashMap<String, Option<Key>>,
}

struct Definition {
    name: String,
    parameters: Vec<String>,
    layout: Vec<Option<usize>>,
    // A parameter used as the entire payload of at least one variant.
    direct_values: Box<[bool]>,
    tags: HashMap<String, usize>,
    // Script constructors can carry closed products as well as a
    // type parameter. Closed fields contribute no parameter index.
    fixed: Vec<bool>,
    products: bool,
    payloads: HashMap<usize, Vec<rowan::GreenNode>>,
}

pub(super) fn parameters(node: &Node) -> Result<HashMap<String, usize>, Diagnostic> {
    if node.children().next().is_some() {
        return Err(unsupported(node));
    }
    let mut params = HashMap::new();
    for t in tokens(node) {
        if t.kind() != K::SigilIdentifier {
            return Err(unsupported(node));
        }
        if params.insert(t.text().to_owned(), params.len()).is_some() {
            return Err(error(node, Cause::Duplicate(t.text().to_owned())));
        }
    }
    Ok(params)
}

fn simple_payload(variant: &Node) -> bool {
    let mut fields = variant.children();
    let Some(field) = fields.next() else {
        return false;
    };
    if fields.next().is_some() {
        return false;
    }
    let ty = if field.kind() == K::TypeExpression {
        field
    } else if field.kind() == K::StructField
        && tokens(&field).next().is_none()
        && let Ok(ty) = one(&field, K::TypeExpression)
    {
        ty
    } else {
        return false;
    };
    ty.first_child().is_none() && tokens(&ty).map(|t| t.kind()).eq([K::SigilIdentifier])
}

pub(super) fn glob(node: &Node) -> Result<String, Diagnostic> {
    let [path, glob] = children(&one(node, K::UseTree)?, [K::UsePath, K::UseGlob])?;
    if glob.children().next().is_some() || path.children().next().is_some() {
        return Err(unsupported(node));
    }
    Ok(tokens(&path).map(|t| t.text().to_owned()).collect())
}

impl Scope {
    pub(super) fn declare(&mut self, node: &Node) -> Result<(), Diagnostic> {
        self.declare_in(node, false)
    }

    pub(super) fn declare_script_enum(&mut self, node: &Node) -> Result<(), Diagnostic> {
        self.declare_in(node, true)
    }

    // Two modules can declare the same name. Register the key here. The
    // table of each module gives it the names that are written there.
    pub(super) fn declare_linked_enum(
        &mut self,
        node: &Node,
        key: String,
    ) -> Result<(), Diagnostic> {
        self.declare_as(node, true, key)
    }

    fn declare_in(&mut self, node: &Node, script: bool) -> Result<(), Diagnostic> {
        if node.kind() == K::UseDeclaration {
            return self.import(node);
        }
        if node.kind() == K::ActDeclaration {
            let (name, act) = Act::parse(node, self.acts.len() as u64)?;
            if self.owners.contains_key(&name)
                || self.structures.contains_key(&name)
                || self.acts.contains_key(&name)
            {
                return Err(error(node, Cause::Duplicate(name)));
            }
            self.acts.insert(name, act);
            return Ok(());
        }
        self.declare_as(node, script, identifier(node)?)
    }

    fn declare_as(&mut self, node: &Node, script: bool, key: String) -> Result<(), Diagnostic> {
        let name = identifier(node)?;
        if self.owners.contains_key(&key)
            || self.structures.contains_key(&key)
            || self.acts.contains_key(&key)
        {
            return Err(error(node, Cause::Duplicate(name)));
        }
        match node.kind() {
            K::TypeDeclaration | K::StructDeclaration => {
                self.structures.insert(name, Structure::parse(node)?);
                return Ok(());
            }
            K::EnumDeclaration => {}
            _ => return Err(unsupported(node)),
        }
        let mut params = HashMap::new();
        let mut layout = Vec::new();
        let mut tags = HashMap::new();
        let mut fixed = Vec::new();
        let mut payloads = HashMap::new();
        for child in node.children() {
            match child.kind() {
                K::DeclarationTypeParameterList => params = parameters(&child)?,
                K::DerivesClause if script => {}
                K::EnumVariant => {
                    let tag = identifier(&child)?;
                    if tags.insert(tag.clone(), layout.len()).is_some() {
                        return Err(error(&child, Cause::Duplicate(tag)));
                    }
                    // A direct parameter keeps the compact layout used by
                    // unary variants. Products have a separate checked
                    // layout, even when they mention a type parameter.
                    let has_fields = child.first_child().is_some();
                    let compound =
                        script && !params.is_empty() && has_fields && !simple_payload(&child);
                    if compound {
                        fixed.push(true);
                        layout.push(None);
                        continue;
                    }
                    let closed = script && params.is_empty() && has_fields;
                    fixed.push(closed);
                    if closed {
                        if let Ok(ty) = one(&child, K::TypeExpression) {
                            payloads.insert(layout.len(), vec![ty.green().into_owned()]);
                        } else if child.children().all(|c| c.kind() == K::StructField)
                            && let Some(fields) = child
                                .children()
                                .map(|field| {
                                    Some(one(&field, K::TypeExpression).ok()?.green().into_owned())
                                })
                                .collect::<Option<Vec<_>>>()
                        {
                            payloads.insert(layout.len(), fields);
                        }
                        layout.push(None);
                        continue;
                    }
                    let payload = if tokens(&child).all(|t| t.kind() == K::Identifier) {
                        child
                            .first_child()
                            .map(|_| one(&child, K::TypeExpression))
                            .transpose()?
                    } else if script
                        && !params.is_empty()
                        && tokens(&child).map(|t| t.kind()).eq([
                            K::Identifier,
                            K::LParen,
                            K::RParen,
                        ])
                        && let Ok(field) = one(&child, K::StructField)
                        && tokens(&field).next().is_none()
                    {
                        // §4.5: one named type parameter in the positional
                        // field list is the same payload as the bare spelling.
                        Some(one(&field, K::TypeExpression)?)
                    } else {
                        return Err(unsupported(&child));
                    };
                    let field = if let Some(ty) = payload {
                        let mut parts = tokens(&ty);
                        let t = parts.next().ok_or_else(|| unsupported(&ty))?;
                        if t.kind() != K::SigilIdentifier
                            || parts.next().is_some()
                            || ty.children().next().is_some()
                        {
                            return Err(unsupported(&ty));
                        }
                        Some(
                            *params
                                .get(t.text())
                                .ok_or_else(|| error(&ty, Cause::Unknown(t.text().to_owned())))?,
                        )
                    } else {
                        None
                    };
                    layout.push(field);
                }
                _ => return Err(unsupported(&child)),
            }
        }
        if layout.is_empty() {
            return Err(unsupported(node));
        }
        let mut direct_values = vec![false; params.len()].into_boxed_slice();
        for &slot in layout.iter().flatten() {
            direct_values[slot] = true;
        }
        self.owners.insert(key, self.offset() + self.types.len());
        self.types.push(Arc::new(Definition {
            direct_values,
            name,
            parameters: {
                let mut ordered = vec![String::new(); params.len()];
                for (name, i) in params {
                    ordered[i] = name;
                }
                ordered
            },
            layout,
            tags,
            products: fixed.contains(&true),
            fixed,
            payloads,
        }));
        Ok(())
    }

    pub(super) fn child(parent: Arc<Self>) -> Self {
        Self {
            parent: Some(parent),
            ..Self::default()
        }
    }

    // Script-local scopes share the prelude and enum definitions. Act
    // and structure declarations in a script have their own catalogues.
    pub(super) fn enum_scope(&self) -> Self {
        debug_assert!(self.acts.is_empty() && self.structures.is_empty());
        Self {
            parent: self.parent.clone(),
            aliases: self.aliases.clone(),
            types: self.types.clone(),
            owners: self.owners.clone(),
            ambiguous: self.ambiguous.clone(),
            open: self.open.clone(),
            ..Self::default()
        }
    }

    // Cache the view owner alongside opt and result. A library scheme
    // must still name the same enum after the caller adds declarations.
    pub(super) const VIEW: &str = "std::data::list::list_view";

    pub(super) fn declare_view(&mut self, node: &Node) -> Result<(), Diagnostic> {
        let name = identifier(node)?;
        let [parameters, empty, leaf, branch] = children(
            node,
            [
                K::DeclarationTypeParameterList,
                K::EnumVariant,
                K::EnumVariant,
                K::EnumVariant,
            ],
        )?;
        let [left, right] = children(&branch, [K::StructField, K::StructField])?;
        let parts = |n: &Node| tokens(n).map(|t| t.text().to_owned()).collect::<Vec<_>>();
        if name != "list_view"
            || parts(&parameters) != ["'a"]
            || parts(&empty) != ["empty"]
            || empty.first_child().is_some()
            || identifier(&leaf)? != "leaf"
            || parts(&one(&leaf, K::TypeExpression)?) != ["'a"]
            || identifier(&branch)? != "node"
        {
            return Err(unsupported(node));
        }
        for field in [left, right] {
            let ty = one(&field, K::TypeExpression)?;
            let arg = one(&ty, K::TypeApplyArgument)?;
            if parts(&ty) != ["list"] || parts(&one(&arg, K::TypeExpression)?) != ["'a"] {
                return Err(unsupported(&field));
            }
        }
        self.owners
            .insert(Self::VIEW.to_owned(), self.offset() + self.types.len());
        self.types.push(Arc::new(Definition {
            name,
            parameters: vec!["'a".into()],
            layout: vec![None, Some(0), None],
            direct_values: Box::new([true]),
            tags: [("empty".into(), 0), ("leaf".into(), 1), ("node".into(), 2)].into(),
            fixed: vec![false, false, true],
            products: true,
            payloads: HashMap::new(),
        }));
        Ok(())
    }

    pub(super) fn view_branch(&self, key: Key) -> bool {
        key.tag == 2 && self.owner(Self::VIEW) == Some(key.owner)
    }

    // A bundled enum has a short name only inside its defining module.
    // Both scopes must refer to the same owner, even under local shadowing.
    pub(super) fn bundled_enum(
        &mut self,
        local: &mut Scope,
        path: &str,
        node: &Node,
    ) -> Result<(), Diagnostic> {
        let name = identifier(node)?;
        let full = format!("{path}::{name}");
        if full == Self::VIEW {
            // A custom prelude has no cached standard interfaces. Register
            // the qualified type when it explicitly loads the list module.
            if self.owner(&full).is_none() {
                self.declare_view(node)?;
            }
            local.types.clone_from(&self.types);
            local.owners.insert(name, self.owner(&full).unwrap());
            return Ok(());
        }
        if self.owner(&full).is_some() {
            return Err(error(node, Cause::Duplicate(full)));
        }
        local.types.clone_from(&self.types);
        local.declare_script_enum(node)?;
        // The table remains available by owner while checking and
        // executing a private module body. Only a public declaration
        // exports a name that a caller may qualify.
        if tokens(node).any(|t| t.kind() == K::PubKw) {
            self.owners.insert(full, local.owners[&name]);
        }
        self.types.push(local.types.last().unwrap().clone());
        Ok(())
    }

    fn offset(&self) -> usize {
        self.parent.as_ref().map_or(0, |p| p.types.len())
    }

    fn def(&self, owner: usize) -> &Arc<Definition> {
        if owner < self.offset() {
            &self.parent.as_ref().unwrap().types[owner]
        } else {
            &self.types[owner - self.offset()]
        }
    }

    // Type names and junction values live in separate namespaces. A
    // local nominal type or scalar alias still takes precedence (§4.1).
    pub(super) fn top_annotation(&self, ty: &Node) -> bool {
        ty.children().all(|part| part.kind() == K::BracketRow) && self.top_endpoint(ty)
    }

    // The input of an arrow shares a node with its tail. The endpoint
    // reader has already checked that the head is a single atom.
    pub(super) fn top_endpoint(&self, ty: &Node) -> bool {
        super::spellings(&ty.green()).eq([(K::Identifier, "any")])
            && !self.declared_type("any")
            && !self.aliases.contains_at(ty, "any")
    }

    pub(super) fn declared_type(&self, name: &str) -> bool {
        self.owners.contains_key(name)
            || self.structures.contains_key(name)
            || self.acts.contains_key(name)
            || self
                .parent
                .as_ref()
                .is_some_and(|parent| parent.declared_type(name))
    }

    pub(super) fn owner(&self, name: &str) -> Option<usize> {
        if self.structures.contains_key(name) {
            return None;
        }
        self.owners
            .get(name)
            .copied()
            .or_else(|| self.parent.as_ref()?.owners.get(name).copied())
    }

    fn import(&mut self, node: &Node) -> Result<(), Diagnostic> {
        let tree = one(node, K::UseTree)?;
        let [path, glob] = children(&tree, [K::UsePath, K::UseGlob])?;
        if glob.children().next().is_some() || path.children().next().is_some() {
            return Err(unsupported(node));
        }
        let name = identifier(&path)?;
        let owner = self
            .owner(&name)
            .ok_or_else(|| error(&path, Cause::Unknown(name)))?;
        self.open_enum(owner);
        Ok(())
    }

    pub(super) fn open_enum(&mut self, owner: usize) {
        let def = self.def(owner).clone();
        for (name, &tag) in &def.tags {
            let key = Key { owner, tag };
            let imported = self.parent.as_ref().and_then(|p| p.open.get(name)).copied();
            let choice = self
                .open
                .entry(name.clone())
                .or_insert(imported.unwrap_or(Some(key)));
            if *choice != Some(key) {
                *choice = None;
            }
        }
    }

    pub(super) fn import_enum_name(&mut self, name: &str, owner: usize) {
        self.owners.insert(name.to_owned(), owner);
        self.ambiguous.remove(name);
    }

    pub(super) fn hide_enum_name(&mut self, name: &str) {
        self.owners.remove(name);
        self.ambiguous.remove(name);
    }

    pub(super) fn ambiguous_enum_name(&mut self, name: String) {
        self.owners.remove(&name);
        self.ambiguous.insert(name);
    }

    pub(super) fn enum_names(&self) -> impl Iterator<Item = &str> {
        self.owners
            .keys()
            .chain(&self.ambiguous)
            .map(String::as_str)
    }

    // The enum that qualifies a constructor.
    pub(super) fn family(&self, name: &str, site: &Node) -> Result<Option<usize>, Diagnostic> {
        if self.ambiguous.contains(name) {
            return Err(error(site, Cause::Ambiguous(name.to_owned())));
        }
        Ok(self.owner(name))
    }

    /// Whether this scope opens constructors beside those of the prelude.
    pub(super) fn opens_constructors(&self) -> bool {
        !self.open.is_empty()
    }

    pub(super) fn opens_constructor(&self, name: &str) -> bool {
        self.open.contains_key(name)
    }

    // Ambiguity is a hit. Only absence lets a formal be treated as
    // an ordinary binder before we have its diagnostic site.
    pub(super) fn open_candidate(&self, name: &str) -> Option<Option<Key>> {
        self.open
            .get(name)
            .or_else(|| self.parent.as_ref()?.open.get(name))
            .copied()
    }

    pub(super) fn resolve(
        &self,
        base: &Node,
        tail: Option<&Node>,
    ) -> Result<Option<Key>, Diagnostic> {
        let name = identifier_text(base)?;
        let Some(tail) = tail else {
            return match self.open_candidate(name.as_ref()) {
                None => Ok(None),
                Some(Some(key)) => Ok(Some(key)),
                Some(None) => Err(error(base, Cause::Ambiguous(name.into_owned()))),
            };
        };
        let owner = self
            .owner(&name)
            .ok_or_else(|| error(base, Cause::Unknown(name.into_owned())))?;
        let variant = identifier_text(tail)?;
        let tag = *self
            .def(owner)
            .tags
            .get(variant.as_ref())
            .ok_or_else(|| error(tail, Cause::Unknown(variant.into_owned())))?;
        Ok(Some(Key { owner, tag }))
    }

    pub(super) fn constructor(&self, owner: usize, name: &str) -> Option<Key> {
        let tag = *self.def(owner).tags.get(name)?;
        Some(Key { owner, tag })
    }

    pub(super) fn layout(&self, owner: usize) -> (usize, &[Option<usize>]) {
        let def = self.def(owner);
        (def.parameters.len(), &def.layout)
    }

    pub(super) fn direct_enum_values(&self, owner: usize) -> &[bool] {
        &self.def(owner).direct_values
    }

    pub(super) fn enums(&self) -> std::ops::Range<usize> {
        0..self.offset() + self.types.len()
    }

    pub(super) fn count(&self, owner: usize) -> usize {
        self.def(owner).layout.len()
    }
    pub(super) fn enum_name(&self, owner: usize) -> &str {
        &self.def(owner).name
    }
    pub(super) fn fixed_types(&self, key: Key) -> Option<Vec<Node>> {
        Some(
            self.def(key.owner)
                .payloads
                .get(&key.tag)?
                .iter()
                .cloned()
                .map(Node::new_root)
                .collect(),
        )
    }

    pub(super) fn unary(&self, key: Key) -> bool {
        let def = self.def(key.owner);
        def.layout[key.tag].is_some() || def.fixed[key.tag]
    }

    pub(super) fn product_patterns(&self, owner: usize) -> bool {
        self.def(owner).products
    }

    pub(super) fn compound(&self, key: Key) -> bool {
        let def = self.def(key.owner);
        !def.parameters.is_empty() && def.fixed[key.tag] && !self.view_branch(key)
    }

    pub(super) fn qualified(&self, key: Key) -> Option<String> {
        let (name, variant) = self.variant(key)?;
        Some(format!("{name}::{variant}"))
    }

    pub(super) fn variant(&self, key: Key) -> Option<(&str, &str)> {
        let name = &self.def(key.owner).name;
        let (variant, _) = self
            .def(key.owner)
            .tags
            .iter()
            .find(|(_, id)| **id == key.tag)?;
        Some((name, variant))
    }

    pub(super) fn result_layout(&self, owner: usize) -> crate::recursive::branch::cases::Layout {
        let def = self.def(owner);
        let mut variants = vec![(String::new(), 0); def.layout.len()];
        for (name, &tag) in &def.tags {
            variants[tag] = (name.clone(), def.layout[tag].map_or(0, |i| i + 1));
        }
        crate::recursive::branch::cases::Layout {
            owner,
            name: def.name.clone(),
            parameters: def.parameters.clone(),
            variants,
        }
    }

    pub(super) fn decl(&self, owner: usize) -> Decl {
        let def = self.def(owner);
        Decl {
            owner,
            arity: def.parameters.len(),
            layout: def.layout.clone(),
        }
    }
}
