//! Borrow resolved declaration identities from the checker in the
//! ordinary CLI only. A spelling by itself grants no host capability.
use super::*;
use crate::recursive::branch::handlers::{ArgSource, FileKind, HostOp, IO_ERRORS};
use terminal::Action;

impl Compiler<'_> {
    pub(super) fn terminal(
        &mut self,
        owner: &str,
        label: &str,
        site: &Node,
    ) -> Check<Option<(usize, HostOp)>> {
        let Some(catalog) = self.catalog else {
            return Ok(None);
        };
        let Some(id) = catalog.operation(owner, label, site)? else {
            return Ok(None);
        };
        let Some(op) = catalog.terminal(id) else {
            return Ok(None);
        };
        let family = match op {
            HostOp::Arguments(ArgSource::Program) => "args",
            HostOp::Clock => "clock",
            HostOp::File(..) | HostOp::Metadata(_) => "file",
            HostOp::Raise(_) => {
                return self
                    .terminals
                    .get(&id)
                    .map(|&key| Some((key, op)))
                    .ok_or_else(|| unsupported(site));
            }
            _ => return Err(unsupported(site)),
        };
        // A callback grant uses the short name. Decline collisions
        // with a local act instead of accidentally sharing its grant.
        if self.operations.contains_key(family)
            || catalog.operation(family, label, site)? != Some(id)
        {
            return Err(unsupported(site));
        }
        if let Some(&key) = self.terminals.get(&id) {
            return Ok(Some((key, op)));
        }
        let key = self.p.parents.len();
        let parent = self.parent(family);
        self.p.parents.push(parent);
        self.p.ports.push(Port {
            argument: None,
            reply: None,
        });
        self.terminals.insert(id, key);
        Ok(Some((key, op)))
    }

    pub(super) fn request(&mut self, owner: &str, label: &str, site: &Node) -> Check<Option<Src>> {
        let Some((key, op)) = self.terminal(owner, label, site)? else {
            return Ok(None);
        };
        if self.p.terminals.actions.contains_key(&key) {
            return Ok(Some(Src::Operation(key as u32)));
        }
        let action = match op {
            HostOp::Arguments(ArgSource::Program) => Action::Arguments,
            HostOp::Clock => Action::Clock(self.instant(site)?),
            HostOp::File(op, _) => Action::File(op, self.file_answers(site)?),
            HostOp::Metadata(_) => self.metadata(site)?,
            _ => return Err(unsupported(site)),
        };
        self.p.terminals.actions.insert(key, action);
        Ok(Some(Src::Operation(key as u32)))
    }
}

const FILE: &str = "std::io::file";
const ERROR: &str = "std::io::file::io_err";
const KIND: &str = "std::io::file::file_kind";
const INSTANT: &str = "std::time::instant";

impl Compiler<'_> {
    // The library's private spellings are relative to its own tree.
    // A same-named user enum retains its own tag and constructor set.
    pub(super) fn variant_owner<'a>(&self, owner: &'a str) -> &'a str {
        match (self.library.owner.as_deref(), owner) {
            (Some(FILE), "file_kind") => KIND,
            (Some(FILE), "io_err") => ERROR,
            _ => owner,
        }
    }

    pub(super) fn file_declarations(&mut self) -> Check<()> {
        let (Some(catalog), Some(root)) = (self.catalog, self.bundled.loaded.get(FILE)) else {
            return Ok(());
        };
        for n in root.children() {
            match n.kind() {
                K::ErrorDeclaration => {
                    self.declare_error_as(&n, format!("{FILE}::{}", identifier(&n)?))?
                }
                K::EnumDeclaration => {
                    self.declare_enum_as(&n, format!("{FILE}::{}", identifier(&n)?))?
                }
                _ => (),
            }
        }
        // Error values may be thrown without a syntactic request. A
        // catch or wrap can still consume the operation before the host.
        for label in IO_ERRORS {
            let id = catalog
                .operation(ERROR, label, root)?
                .ok_or_else(|| unsupported(root))?;
            if catalog.terminal(id) != Some(HostOp::Raise(label)) {
                return Err(unsupported(root));
            }
            let key = *self
                .operations
                .get(ERROR)
                .and_then(|ops| ops.get(label))
                .ok_or_else(|| unsupported(root))?;
            self.terminals.insert(id, key);
            self.p.terminals.actions.insert(key, Action::Raise(label));
        }
        Ok(())
    }

    fn instant(&mut self, site: &Node) -> Check<Arc<Structure>> {
        let layout = self.layout(site, INSTANT)?;
        if layout.keys.len() != 1 || layout.keys[0].as_ref() != "epoch_nanos" {
            return Err(unsupported(site));
        }
        self.fields.insert("epoch_nanos".into());
        Ok(layout)
    }

    fn prelude_tag(&mut self, name: &str) -> Arc<Tag> {
        let tag = self
            .labels
            .get(name)
            .copied()
            .unwrap_or_else(|| self.tag(name, Vec::new()));
        self.p.tags[tag as usize].clone()
    }

    fn tags<const N: usize>(
        &self,
        owner: &str,
        names: [&str; N],
        site: &Node,
    ) -> Check<[Arc<Tag>; N]> {
        let mut tags = Vec::with_capacity(N);
        for name in names {
            let &id = self
                .labels
                .get(&format!("{owner}::{name}"))
                .ok_or_else(|| unsupported(site))?;
            tags.push(self.p.tags[id as usize].clone());
        }
        tags.try_into().map_err(|_| unsupported(site))
    }

    fn file_answers(&mut self, site: &Node) -> Check<Arc<terminal::Answers>> {
        if let Some(answers) = &self.answers {
            return Ok(answers.clone());
        }
        let answers = Arc::new(terminal::Answers {
            ok: self.prelude_tag("result::ok"),
            err: self.prelude_tag("result::err"),
            errors: self.tags(ERROR, IO_ERRORS, site)?,
        });
        self.answers = Some(answers.clone());
        Ok(answers)
    }

    fn metadata(&mut self, site: &Node) -> Check<Action> {
        let layout = self.layout(site, "std::io::file::file_meta")?;
        if !layout
            .keys
            .iter()
            .map(AsRef::as_ref)
            .eq(["kind", "size", "readonly", "modified"])
        {
            return Err(unsupported(site));
        }
        self.fields
            .extend(layout.keys.iter().map(|name| name.to_string()));
        Ok(Action::Metadata(Box::new(terminal::Metadata {
            layout,
            kinds: self.tags(KIND, FileKind::ALL.map(|(_, label)| label), site)?,
            nil: self.prelude_tag("opt::nil"),
            just: self.prelude_tag("opt::just"),
            instant: self.instant(site)?,
        })))
    }
}
