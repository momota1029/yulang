//! Read operations before any handler or call site. The mark is stable
//! for the declaration, independent of the position of its first use.
use super::super::super::{
    acts,
    aliases::{after_path, atomic, has_path},
    branch::condition,
    children,
    expressions::strip,
    modules::NameMap,
};
use super::*;
use crate::effect::call::Permission;

mod hdf5;

#[derive(Clone, Default)]
pub(in super::super) struct Catalog {
    pub(super) functions: Vec<(u64, Node, Option<usize>)>,
    pub(super) errors: errors::Errors,
    names: HashMap<String, (u64, usize)>,
    // Keyed by spelling first so global lookups need no ancestor walk.
    scoped: NameMap<rustc_hash::FxHashMap<Node, (u64, usize)>>,
    // The linker can expose a private installation through a public
    // declaration. Only a resolved slot can use its qualified identity.
    linked_families: NameMap<(u64, usize)>,
    // A manuscript anchor also declares a file-local operation family.
    references: std::collections::HashSet<u64>,
    // Declarations of a program of several modules, by the module that
    // sees them. A child module registers its own under their keys.
    modules: Rc<EffectNames>,
    labels: HashMap<u64, String>,
    pub(super) methods: super::methods::Methods,
    imports: NameMap<(Node, u64, usize)>,
    operation_exports: HashMap<&'static str, HashMap<String, usize>>,
    // A library may expose the effect in a signature but keep the
    // operations implementing its public functions inside the module.
    local_operations: HashMap<usize, Node>,
    // Source visibility belongs to the original declaration. Aliases
    // and re-exports may rename a family but do not widen its members.
    script_acts: HashMap<u64, ScriptAct>,
    pub(in super::super) lexical_arm_exports: Rc<HashMap<Node, String>>,
    // Host capabilities belong to declaration identities. A local
    // declaration with the same spelling is an ordinary effect.
    pub(in super::super) writer: Option<usize>,
    clock: Option<usize>,
    pub(super) print_job: Option<(usize, usize)>,
    pub(super) layout: HashMap<usize, crate::typeset::deferred::Query>,
    pub(super) hosts: HashMap<usize, HostOp>,
    pub(super) instances: HashMap<u64, Vec<Node>>,
    by_parent: HashMap<u64, HashMap<String, usize>>,
    // Shared with inference graphs. Singleton parents need no expansion.
    pub(in super::super) siblings: Rc<HashMap<u64, Box<[u64]>>>,
    pub(super) ops: Vec<Signature>,
    pub(super) replies: HashMap<usize, Payload>,
    named_replies: Vec<(usize, Node)>,
    unresolved_return_rows: Vec<(usize, Node)>,
    // Declared row bounds, not additional VM requests or permissions.
    return_rows: HashMap<usize, Box<[rows::Operation]>>,
}

// §2.2. The `our` operations and functions of an act in source.
#[derive(Clone)]
struct ScriptAct {
    access: Access,
    operations: std::collections::HashSet<usize>,
    methods: std::collections::HashSet<String>,
}

#[derive(Clone)]
pub(super) struct Signature {
    pub family: Option<Arc<rows::Family>>,
    pub mark: Mark,
    pub payload: Payload,
    pub input: Ty,
    pub output: Ty,
}

// The act binds each parameter once, across all its operations. A
// parameter has one kind even if the first use is inside a callback.
pub(super) struct Parameter {
    index: usize,
    kind: Option<ParameterKind>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ParameterKind {
    Value,
    Row,
}

impl Parameter {
    pub(super) fn slot(&mut self, kind: ParameterKind, site: &Node) -> Check<usize> {
        if *self.kind.get_or_insert(kind) != kind {
            return Err(mismatch(site));
        }
        Ok(self.index)
    }
}

pub(in super::super) struct Template {
    pub(in super::super) argument_row: Option<Node>,
    pub(in super::super) position: Option<usize>,
    pub(in super::super) definition: Option<Rc<bindings::Definition>>,
    pub(super) queue: Option<queue::Entry>,
    pub(super) wrap: Option<String>,
    pub(super) parameters: state::Parameters,
    pub(super) ty: Option<Ty>,
    pub(super) result: Option<Node>,
    pub(super) arms: Rc<Arms>,
}

pub(super) struct Arms {
    pub(super) values: Vec<Arm>,
    pub(super) operations: Vec<(usize, Arm, String)>,
}

pub(super) struct Arm {
    pub pattern: Option<Node>,
    pub guard: Option<Node>,
    pub body: Body,
}

pub(super) enum Body {
    User(Node),
    Error(errors::Route),
}

impl Ty {
    pub(super) fn payload(self) -> Option<rows::Payload> {
        use rows::{Bound, Payload};
        match self {
            Self::Packet(id) => Some(Payload::Packet(id)),
            Self::ProductReply(id) => Some(Payload::Reply(id)),
            Self::Nominal(id) | Self::NominalReply(id) => Some(Payload::Record(id)),
            Self::UnresolvedReply => unreachable!("resolve operation signatures before use"),
            Self::NetResult(ok) => Some(Payload::NetResult(ok)),
            Self::SystemResult(op, layout) => Some(Payload::SystemResult(op, layout)),
            Self::Handle(id, _)
            | Self::Bytes(id)
            | Self::Request(id)
            | Self::Record(id, _)
            | Self::Path(id)
            | Self::Metadata(id) => Some(Payload::Record(id)),
            Self::IoResult(FileOp::ReadAt) => Some(Payload::IoPair(Bound::RANGE)),
            Self::IoResult(FileOp::ReadChunk) => Some(Payload::IoPair(Bound::scalar(Base::Int))),
            Self::IoResult(op) => Some(Payload::IoResult(if op == FileOp::Load {
                Bound::scalar(Base::Str)
            } else {
                Bound::UNIT
            })),
            Self::List(b) => Some(Payload::List(Bound::scalar(b))),
            Self::Unit => Some(Payload::Scalar(Bound::UNIT)),
            Self::Scalar(b) => Some(Payload::Scalar(Bound::scalar(b))),
            Self::Never => Some(Payload::Scalar(Bound::default())),
            Self::Local(i) => Some(Payload::Local(i)),
            Self::Param(i) => Some(Payload::Parameter(i)),
        }
    }
}

impl Arm {
    fn row_arm(&self) -> Option<rows::Arm> {
        let Body::User(body) = &self.body else {
            return None;
        };
        Some(rows::Arm {
            pattern: self.pattern.clone(),
            guard: self.guard.clone(),
            body: body.clone(),
        })
    }
}

impl Catalog {
    #[cfg(test)]
    pub(in super::super) fn sequence_keys(&self) -> Option<(usize, Vec<(u64, u64)>)> {
        Some((
            self.writer?,
            self.ops
                .iter()
                .map(|s| (s.mark.parent, s.mark.op))
                .collect(),
        ))
    }

    pub(in super::super) fn declare(
        &mut self,
        node: &Node,
        types: &declarations::Scope,
        base: usize,
        position: Option<usize>,
    ) -> Check<()> {
        self.declare_in(node, types, base, position, None, None)
    }

    pub(in super::super) fn declare_script_act(
        &mut self,
        node: &Node,
        types: &declarations::Scope,
        base: usize,
        position: Option<usize>,
        module: Option<(String, &str)>,
    ) -> Check<()> {
        self.declare_in(node, types, base, position, None, Some(module))
    }

    pub(in super::super) fn install_names(&mut self, names: Rc<EffectNames>) {
        self.modules = names;
    }

    pub(in super::super) fn declare_reference(
        &mut self,
        act: &Node,
        types: &declarations::Scope,
        base: usize,
        position: usize,
        site: &Node,
        name: &str,
    ) -> Check<()> {
        if self.names.contains_key(name) {
            return Err(error(site, Cause::Duplicate(name.into())));
        }
        self.declare_script_act(act, types, base, Some(position), None)?;
        // The authored file and the instantiated companion see exactly
        // the same family. A sibling file with this spelling has its own.
        let family = self.names.remove(name).unwrap();
        self.references.insert(family.0);
        let scopes = self.scoped.entry(name.into()).or_default();
        scopes.insert(act.clone(), family);
        if scopes
            .insert(site.ancestors().last().unwrap(), family)
            .is_some()
        {
            return Err(error(site, Cause::Duplicate(name.into())));
        }
        Ok(())
    }

    /// A local reference can have the spelling of a type in the prelude.
    /// Resolve its own operations on both the generated companion and the
    /// authored file, without hiding other members such as result::ok.
    pub(in super::super) fn reference_operation(
        &self,
        owner: &str,
        member: &str,
        site: &Node,
    ) -> bool {
        !self.references.is_empty()
            && self.family(owner, site).is_some_and(|(parent, _)| {
                self.references.contains(&parent) && self.by_parent[&parent].contains_key(member)
            })
    }

    pub(in super::super) fn has_unresolved_replies(&self) -> bool {
        !self.named_replies.is_empty()
    }

    pub(in super::super) fn resolve_named_replies(
        &mut self,
        attached: &attached::Catalog,
        mut owner: impl FnMut(&Node) -> Option<String>,
    ) -> Check<()> {
        for (id, site) in std::mem::take(&mut self.named_replies) {
            let owner = owner(&site).ok_or_else(|| unsupported(&site))?;
            let layout = attached
                .layouts
                .get(&owner)
                .filter(|layout| {
                    layout.arity == 0
                        && !layout.positional
                        && layout.fields.as_ref().is_some_and(|fields| {
                            fields
                                .iter()
                                .all(|(_, col)| matches!(col, attached::Column::Fixed(_)))
                        })
                })
                .ok_or_else(|| unsupported(&site))?;
            self.ops[id].output = Ty::NominalReply(layout.id);
        }
        Ok(())
    }

    pub(in super::super) fn resolve_return_rows(&mut self) -> Check<()> {
        for (id, row) in std::mem::take(&mut self.unresolved_return_rows) {
            // Resolve names at the signature, after every act has its keys.
            // A qualified entry would also need the module linker to reject
            // a shadowed standard path. This fragment accepts bare names.
            if let Some(entry) = row.children().find(|entry| entry.first_child().is_some()) {
                return Err(unsupported(&entry));
            }
            let mut extra = attached::Contract::fixed_row(self, &row)?;
            let mark = &self.ops[id].mark;
            extra.retain(|op| (op.parent, op.op) != (mark.parent, mark.op));
            if !extra.is_empty() {
                self.return_rows.insert(id, extra.into_boxed_slice());
            }
        }
        Ok(())
    }

    pub(in super::super) fn return_row(&self, id: usize) -> &[rows::Operation] {
        self.return_rows.get(&id).map_or(&[], |row| row.as_ref())
    }

    pub(in super::super) fn library_act(
        &mut self,
        node: &Node,
        types: &declarations::Scope,
        base: usize,
        path: &str,
        attached: &attached::Catalog,
    ) -> Check<()> {
        let name = identifier(&node.first_child().ok_or_else(|| unsupported(node))?)?;
        let qualified = format!("{path}::{name}");
        self.declare_in(node, types, base, None, Some((path, attached)), None)?;
        let (parent, arity) = self
            .names
            .remove(&qualified)
            .ok_or_else(|| unsupported(node))?;
        let entry = (node.ancestors().last().unwrap(), parent, arity);
        if qualified == "std::yumark::print_job" {
            // No public host alias. Resolve only inside the typeset declaration tree.
            self.scoped
                .entry(name)
                .or_default()
                .insert(entry.0, (parent, arity));
            let ops = &self.by_parent[&parent];
            let text = Ty::Scalar(Base::Str);
            let strings = Ty::List(Base::Str);
            let operation = |name: &str, input, output| {
                let &id = ops.get(name).ok_or_else(|| unsupported(node))?;
                if (self.ops[id].input, self.ops[id].output) != (input, output) {
                    return Err(unsupported(node));
                }
                Ok(id)
            };
            for (name, source) in [
                ("options", ArgSource::Typeset),
                ("destination", ArgSource::Destination),
            ] {
                self.hosts.insert(
                    operation(name, Ty::Unit, strings)?,
                    HostOp::Arguments(source),
                );
            }
            let start = operation("start", text, Ty::Unit)?;
            let line = operation("line", text, Ty::Unit)?;
            self.print_job = Some((start, line));
            self.hosts.insert(start, HostOp::Write);
            self.hosts.insert(line, HostOp::Write);
            use crate::recursive::branch::handlers::ShapeOp;
            for (name, action) in [("recall", ShapeOp::Recall), ("remember", ShapeOp::Remember)] {
                self.hosts
                    .insert(operation(name, text, text)?, HostOp::Shape(action));
            }
            return Ok(());
        }
        self.imports.insert(qualified.clone(), entry.clone());
        self.imports.insert(name, entry);
        if !tokens(node).any(|t| t.text() == "host") {
            return Ok(());
        }
        let ops = &self.by_parent[&parent];
        if let Some((name, op)) = match qualified.as_str() {
            "std::yumark::resource" => Some(("read", HostOp::Resource)),
            "std::window::host::surface" => Some(("exchange", HostOp::Window)),
            _ => None,
        } {
            let text = Ty::Scalar(Base::Str);
            let &id = ops.get(name).ok_or_else(|| unsupported(node))?;
            if ops.len() != 1 || (self.ops[id].input, self.ops[id].output) != (text, text) {
                return Err(unsupported(node));
            }
            self.hosts.insert(id, op);
            return Ok(());
        }
        if qualified == "std::yumark::layout" {
            use crate::typeset::deferred::Query::*;
            let text = Ty::Scalar(Base::Str);
            let number = Ty::Scalar(Base::Int);
            for (name, query, arg, result) in [
                ("reference", Reference, text, text),
                ("page", Page, text, number),
                ("here", Here, Ty::Unit, number),
                ("pages", Pages, Ty::Unit, number),
                ("width", Width, text, number),
            ] {
                let &id = ops.get(name).ok_or_else(|| unsupported(node))?;
                if (self.ops[id].input, self.ops[id].output) != (arg, result) {
                    return Err(unsupported(node));
                }
                self.layout.insert(id, query);
            }
            return Ok(());
        }
        if matches!(
            qualified.as_str(),
            "std::io::net::net" | "std::io::net::server"
        ) && ops.len() == 2
        {
            return Ok(());
        }
        if qualified == "std::io::file::file" && ops.len() == 9 {
            return Ok(());
        }
        if matches!(
            qualified.as_str(),
            "std::io::process::process" | "std::io::env::env" | "std::io::http::http"
        ) && ops.len() == 1
        {
            return Ok(());
        }
        if qualified == "std::io::hdf5" {
            return self.hdf5(parent, types, node);
        }
        if qualified == "std::io::read_stream" && ops.len() == 4 {
            use ReadStreamOp::*;
            let path = Ty::Path(types.path_layout.ok_or_else(|| unsupported(node))?);
            let int = Ty::Scalar(Base::Int);
            for (name, op, arg, result) in [
                ("gzip", Gzip, path, int),
                ("sra", Sra, path, int),
                ("read", Read, int, Ty::Scalar(Base::Str)),
                ("close", Close, int, Ty::Unit),
            ] {
                let &id = ops.get(name).ok_or_else(|| unsupported(node))?;
                let sig = &self.ops[id];
                if (sig.input, sig.output) != (arg, result) {
                    return Err(unsupported(node));
                }
                self.hosts.insert(id, HostOp::ReadStream(op));
            }
            return Ok(());
        }
        if qualified == "std::io::float_rows" && ops.len() == 4 {
            let int = Ty::Scalar(Base::Int);
            let row = Ty::List(Base::Float);
            for (name, op, result) in [
                ("create", RowOp::Create, int),
                ("push", RowOp::Push, Ty::Unit),
                ("get", RowOp::Get, row),
                ("close", RowOp::Close, Ty::Unit),
            ] {
                let &id = ops.get(name).ok_or_else(|| unsupported(node))?;
                let sig = &self.ops[id];
                let valid = match op {
                    RowOp::Create => sig.input == Ty::Unit,
                    RowOp::Close => sig.input == int,
                    RowOp::Push => sig.payload.row_pair(row),
                    RowOp::Get => sig.payload.row_pair(int),
                };
                if !valid || sig.output != result {
                    return Err(unsupported(node));
                }
                self.hosts.insert(id, HostOp::Rows(op));
            }
            return Ok(());
        }
        if qualified == "std::io::args"
            && ops.len() == 1
            && let Some(&id) = ops.get("get")
            && let (Ty::Unit, Ty::List(Base::Str)) = (self.ops[id].input, self.ops[id].output)
        {
            self.hosts.insert(id, HostOp::Arguments(ArgSource::Program));
            return Ok(());
        }
        if qualified == "std::time::clock"
            && ops.len() == 1
            && let Some(&id) = ops.get("now")
            && let (Ty::Unit, Ty::Record(layout, Base::Int)) =
                (self.ops[id].input, self.ops[id].output)
            && attached
                .layouts
                .get("std::time::instant")
                .is_some_and(|l| l.id == layout)
        {
            self.clock = Some(id);
            return Ok(());
        }
        Err(unsupported(node))
    }

    pub(in super::super) fn host_catalog(&self) -> Option<&Self> {
        (self.clock.is_some() || !self.hosts.is_empty()).then_some(self)
    }

    pub(in super::super) fn terminal(&self, operation: usize) -> Option<HostOp> {
        if self.writer == Some(operation) {
            Some(HostOp::Write)
        } else if self.clock == Some(operation) {
            Some(HostOp::Clock)
        } else {
            self.hosts.get(&operation).copied()
        }
    }

    fn declare_in(
        &mut self,
        node: &Node,
        types: &declarations::Scope,
        base: usize,
        position: Option<usize>,
        module: Option<(&str, &attached::Catalog)>,
        // An act of the program, with its key and path in a child module.
        script: Option<Option<(String, &str)>>,
    ) -> Check<()> {
        let script_act = script.is_some();
        let [head, block] = children(node, [K::TypeExpression, K::IndentedStatementBlock])?;
        let mut params = HashMap::new();
        for arg in head.children() {
            if arg.kind() != K::TypeApplyArgument {
                return Err(unsupported(&arg));
            }
            let param = acts::variable(&one(&arg, K::TypeExpression)?)?;
            let slot = Parameter {
                index: params.len(),
                kind: None,
            };
            if params.insert(param.clone(), slot).is_some() {
                return Err(error(&arg, Cause::Duplicate(param)));
            }
        }
        let name = identifier(&head)?;
        let key = module.map(|(path, _)| format!("{path}::{name}"));
        let parent = if let Some((key, path)) = script.flatten() {
            self.register_child(&head, key, path, base, params.len())?
        } else {
            let key = key.as_deref().unwrap_or(&name);
            self.register(&head, key, base, params.len())?
        };
        if script_act {
            self.script_acts.insert(
                parent,
                ScriptAct {
                    access: Access::Band(self.modules.bands.of(node)),
                    operations: Default::default(),
                    methods: Default::default(),
                },
            );
        }
        let family = (!params.is_empty()).then(|| {
            Arc::new(rows::Family {
                name: self.label(parent, &name).to_owned(),
                arity: params.len(),
            })
        });
        let host = tokens(node).any(|t| t.text() == "host");
        let ordinary_script = script_act && !host;
        let mut entries = HashMap::new();
        for stmt in acts::statements(&block) {
            let binding = one(&stmt, K::BindingStatement)?;
            let (pat, body) = acts::member_parts(&binding, &[K::OurKw, K::PubKw])?;
            let band_local = binding
                .first_child()
                .is_some_and(|header| tokens(&header).any(|t| t.kind() == K::OurKw));
            if let Some(body) = body {
                if band_local && let Some(act) = self.script_acts.get_mut(&parent) {
                    let id = pat.first_child().ok_or_else(|| unsupported(&pat))?;
                    act.methods.insert(identifier(&id)?);
                }
                if pat
                    .children()
                    .any(|p| p.kind() == K::PatternCallTail && p.children().count() != 1)
                {
                    self.functions.push((parent, binding, position));
                    continue;
                }
                // A method may precede the operation that uses this
                // parameter. Record its identity now, resolve arms later.
                let answer = pat
                    .last_child()
                    .filter(|ann| ann.kind() == K::PatternTypeAnnotation)
                    .and_then(|ann| one(&ann, K::TypeExpression).ok())
                    .and_then(|ty| product::parameter_variable(&ty));
                let slot = answer
                    .as_ref()
                    .and_then(|name| params.get_mut(name))
                    .map(|p| p.slot(ParameterKind::Value, &pat))
                    .transpose()?;
                self.methods.defer(parent, &name, pat, body, position, slot);
                continue;
            }
            let [id, ann] = children(&pat, [K::IdentifierPattern, K::PatternTypeAnnotation])?;
            let key = identifier(&id)?;
            let sig = one(&ann, K::TypeExpression)?;
            let mut parts = after_path(&sig).peekable();
            let arg = parts.next_if(|n| Ty::argument(n) || n.kind() == K::NamedRecordType);
            let arrow = parts
                .next()
                .filter(|c| c.kind() == K::TypeArrowTail)
                .ok_or_else(|| unsupported(&sig))?;
            if parts.next().is_some() || !tokens(&arrow).map(|t| t.kind()).eq([K::Arrow]) {
                return Err(unsupported(&sig));
            }
            let mut locals = HashMap::new();
            let (input, payload) = if let Some((system::HTTP, attached)) = module {
                (
                    Ty::Packet(self.ops.len()),
                    Payload::http(arg.as_ref().ok_or_else(|| unsupported(&sig))?, attached)?,
                )
            } else if let Some((net::MODULE, attached)) = module
                && name == "server"
                && key == "respond"
            {
                (
                    Ty::Packet(self.ops.len()),
                    Payload::respond(arg.as_ref().ok_or_else(|| unsupported(&sig))?, attached)?,
                )
            } else if let Some((net::MODULE, attached)) = module
                && arg.is_none()
                && identifier(&sig).as_deref() == Ok("listener")
            {
                (
                    net::handle_ty(attached, net::LISTENER, &sig)?,
                    Payload::Single,
                )
            } else if ordinary_script
                && tokens(&sig).next().is_none()
                && let Some(input) = arg.as_ref().and_then(|g| Ty::grouped_atom(types, g))
            {
                (input, Payload::Single)
            } else if ordinary_script
                && arg.is_none()
                && let Some(name) = types.aliases.operation_domain(&sig)
            {
                let input = if name == "unit" {
                    Ty::Unit
                } else {
                    Ty::Scalar(Base::from_name(name).ok_or_else(|| unsupported(&sig))?)
                };
                (input, Payload::Single)
            } else if let Some(group) = &arg
                && (group.kind() == K::NamedRecordType
                    || (group.kind() == K::ParenthesizedTypeGroup && group.first_child().is_some()))
                && tokens(&sig).next().is_none()
            {
                (
                    Ty::Packet(self.ops.len()),
                    Payload::operation(group, types, &mut params)?,
                )
            } else {
                (
                    Ty::signature(types, &sig, arg, &mut params, &mut locals)?,
                    Payload::Single,
                )
            };
            if input == Ty::Never {
                return Err(unsupported(&sig));
            }
            let result = one(&arrow, K::TypeExpression)?;
            let mut fields = after_path(&result).peekable();
            let return_row = fields.next_if(|n| n.kind() == K::BracketRow);
            let result_arg = fields.next_if(|n| {
                Ty::argument(n)
                    || (n.kind() == K::NamedRecordType
                        && ordinary_script
                        && family.is_none()
                        && locals.is_empty()
                        && !payload.has_callback())
            });
            let extra = fields.next();
            let output = if let Some(row) = return_row {
                // §5.1: a closed named row adds to the declaring operation.
                // Keep higher-order, polymorphic and structured signatures
                // on their existing paths; this arm only accepts scalar replies.
                if !ordinary_script
                    || family.is_some()
                    || !matches!(input, Ty::Unit | Ty::Scalar(_))
                    || extra.is_some()
                {
                    return Err(unsupported(&result));
                }
                let output = match &result_arg {
                    None => Ty::read(types, &result, None)?,
                    Some(group) if tokens(&result).next().is_none() => {
                        Ty::grouped_atom(types, group).ok_or_else(|| unsupported(&result))?
                    }
                    _ => return Err(unsupported(&result)),
                };
                if !matches!(output, Ty::Scalar(_)) {
                    return Err(unsupported(&result));
                }
                if row.first_child().is_some() {
                    self.unresolved_return_rows.push((self.ops.len(), row));
                }
                output
            } else if let Some((net::MODULE, attached)) = module {
                net::output(&result, attached)?
            } else if let Some((path @ (system::PROCESS | system::ENV | system::HTTP), attached)) =
                module
            {
                system::output(path, &result, attached)?
            } else if let Some((path, attached)) = module
                && types.path_layout.is_some()
                && result.first_child().is_none()
                && let Some(layout) = attached
                    .layouts
                    .get(&format!("{path}::{}", identifier(&result)?))
                && layout.arity == 0
            {
                Ty::Metadata(layout.id)
            } else if types.path_layout.is_some()
                && identifier(&result).is_ok_and(|name| name == "result")
            {
                Ty::IoResult(file::signature(&result)?)
            } else if let Some((path, attached)) = module
                && extra.is_none()
                && result_arg.is_none()
                && let Ok(name) = identifier(&result)
                && let Some(layout) = attached.layouts.get(&format!("{path}::{name}"))
                && layout.arity == 0
                && let Some([(_, attached::Column::Fixed(base))]) = layout.fields.as_deref()
            {
                // A closed host record uses one VM slot and keeps its
                // nominal head in both the reply and k's argument.
                Ty::Record(layout.id, *base)
            } else if ordinary_script
                && extra.is_none()
                && tokens(&result).next().is_none()
                && let Some(output) = result_arg.as_ref().and_then(|g| Ty::grouped_atom(types, g))
            {
                output
            } else if let Some(group) = &result_arg
                && extra.is_none()
                && (group.kind() == K::NamedRecordType
                    || (group.kind() == K::ParenthesizedTypeGroup
                        && group.children().nth(1).is_some()))
                && tokens(&result).next().is_none()
            {
                self.product_output(self.ops.len(), group, types)?
            } else {
                let ordinary = if extra.is_some() {
                    Err(unsupported(&result))
                } else {
                    Ty::signature(types, &result, result_arg, &mut params, &mut locals)
                };
                match ordinary {
                    Ok(ty) => ty,
                    Err(_)
                        if script_act
                            && family.is_none()
                            && tokens(&result).map(|t| t.kind()).eq([K::Identifier])
                            && result.children().all(|n| n.kind() == K::TypePathTail) =>
                    {
                        let declared = types.aliases.declared_at(&result);
                        let declared = declared.unwrap_or_else(|| result.clone());
                        self.named_replies.push((self.ops.len(), declared));
                        Ty::UnresolvedReply
                    }
                    Err(err) => return Err(err),
                }
            };
            // The direct echo path freezes a single value. A reply
            // selected from inside a callback packet needs its own link.
            if payload.has_callback() && matches!(output, Ty::Local(_)) {
                return Err(unsupported(&result));
            }
            let mark = Mark {
                parent,
                op: entries.len() as u64,
                weight: Vec::new(),
            };
            if entries.insert(key.clone(), self.ops.len()).is_some() {
                return Err(error(&id, Cause::Duplicate(key)));
            }
            if band_local {
                if module.is_some() && !host {
                    self.local_operations
                        .insert(self.ops.len(), node.ancestors().last().unwrap());
                }
                if let Some(act) = self.script_acts.get_mut(&parent) {
                    act.operations.insert(self.ops.len());
                }
            }
            self.ops.push(Signature {
                family: family.clone(),
                mark,
                payload,
                input,
                output,
            });
        }
        self.members(parent, entries);
        Ok(())
    }

    pub(super) fn register(
        &mut self,
        site: &Node,
        name: &str,
        base: usize,
        arity: usize,
    ) -> Check<u64> {
        if matches!(name, "builtin" | "_") {
            return Err(unsupported(site));
        }
        let parent = (base + self.by_parent.len()) as u64;
        let prior = self.names.insert(name.to_owned(), (parent, arity));
        if prior.is_some() {
            return Err(error(site, Cause::Duplicate(name.into())));
        }
        Ok(parent)
    }

    pub(super) fn register_child(
        &mut self,
        site: &Node,
        key: String,
        path: &str,
        base: usize,
        arity: usize,
    ) -> Check<u64> {
        let name = path.rsplit("::").next().unwrap_or(path);
        if matches!(name, "builtin" | "_") {
            return Err(unsupported(site));
        }
        let parent = (base + self.by_parent.len()) as u64;
        self.names.insert(key, (parent, arity));
        self.labels.insert(parent, path.to_owned());
        Ok(parent)
    }

    pub(in super::super) fn console(
        &mut self,
        module: &Node,
        types: &declarations::Scope,
        base: usize,
    ) -> Check<()> {
        let act = module
            .first_child()
            .filter(|item| {
                item.kind() == K::ActDeclaration && tokens(item).any(|t| t.text() == "host")
            })
            .ok_or_else(|| unsupported(module))?;
        self.declare(&act, types, base, None)?;
        let id = self
            .operation("out", "write", &act)?
            .ok_or_else(|| unsupported(&act))?;
        if !matches!(
            (self.ops[id].input, self.ops[id].output),
            (Ty::Scalar(Base::Str), Ty::Unit)
        ) {
            return Err(unsupported(&act));
        }
        self.writer = Some(id);
        self.publish_imports(module, text::CONSOLE);
        Ok(())
    }

    // Called after collecting a bundled module, before collecting user acts.
    // A local homonym shadows the import only outside the defining module.
    pub(in super::super) fn publish_imports(&mut self, module: &Node, path: &str) {
        for (name, (parent, arity)) in self.names.drain() {
            let entry = (module.clone(), parent, arity);
            self.imports
                .insert(format!("{path}::{name}"), entry.clone());
            self.imports.insert(name, entry);
        }
    }

    // A compiler-supplied handler must see its own operations without
    // introducing either short or qualified names in the client.
    pub(in super::super) fn private_imports(&mut self, module: &Node, path: &str) {
        for (name, family) in self.names.drain() {
            let key = format!("{path}::{name}");
            self.linked_families.insert(key.clone(), family);
            for key in [key, name] {
                self.scoped
                    .entry(key)
                    .or_default()
                    .insert(module.clone(), family);
            }
        }
    }

    // §2.2. Revisited annotations resolve in their declaring module, even
    // when instantiation or dispatch occurs in a different module.
    fn scoped_family(
        &self,
        name: &str,
        site: &Node,
        slot: Option<&EffectSlot>,
    ) -> Option<(u64, usize)> {
        if let Some(EffectSlot::Known(key)) = slot
            && let Some(entry) = self
                .names
                .get(key)
                .or_else(|| self.linked_families.get(key))
        {
            return Some(*entry);
        }
        let owners = self.scoped.get(name)?;
        site.ancestors().find_map(|node| owners.get(&node).copied())
    }

    /// The name that identifies an effect wherever it is shown.
    pub(in super::super) fn label<'a>(&'a self, parent: u64, written: &'a str) -> &'a str {
        self.labels.get(&parent).map_or(written, String::as_str)
    }

    pub(super) fn unhandled(&self, id: usize, site: &Node) -> Diagnostic {
        let mark = &self.ops[id].mark;
        Diagnostic {
            operation: self.operation_name(mark.parent, id).map(Into::into),
            ..error(site, Cause::Unhandled(mark.clone()))
        }
    }

    // Only a rejected program needs the way back from an operation to its
    // name. An import has a short and a long name, so take the short one.
    fn operation_name(&self, parent: u64, id: usize) -> Option<String> {
        // Name the public effect, not a private operation that callers
        // cannot mention in an arm. Keep the module identity for hints.
        if self.local_operations.contains_key(&id) {
            return self
                .imports
                .iter()
                .find(|(name, entry)| entry.1 == parent && name.contains("::"))
                .map(|(name, _)| name.clone());
        }
        let own = self.names.iter().filter(|(_, e)| e.0 == parent);
        let scoped = self
            .scoped
            .iter()
            .filter(|(_, owners)| owners.values().any(|e| e.0 == parent));
        let imported = self.imports.iter().filter(|(_, e)| e.1 == parent);
        let names = own
            .map(|(name, _)| name)
            .chain(scoped.map(|(name, _)| name))
            .chain(imported.map(|(name, _)| name));
        let effect = match self.labels.get(&parent) {
            Some(path) => path,
            None => names.min_by_key(|name| (name.len(), *name))?,
        };
        let (op, _) = self.by_parent.get(&parent)?.iter().find(|e| *e.1 == id)?;
        // §3c.2. `last`, `next` and `redo` are written without their act.
        if self
            .imports
            .get("std::control::flow::loop")
            .is_some_and(|e| e.1 == parent)
        {
            return Some(op.clone());
        }
        Some(format!("{effect}::{op}"))
    }

    // Why a name denotes no effect.
    pub(in super::super) fn unknown_family(&self, name: String, site: &Node) -> Diagnostic {
        error(
            site,
            if self.modules.slot(&name, site) == Some(&EffectSlot::Ambiguous) {
                Cause::Ambiguous(name)
            } else {
                Cause::Unknown(name)
            },
        )
    }

    pub(in super::super) fn family(&self, name: &str, site: &Node) -> Option<(u64, usize)> {
        self.family_at(name, site, self.modules.slot(name, site))
    }

    // The same lexical decision controls both the declared key and
    // whether the unqualified host name is visible as a fallback.
    fn family_at(
        &self,
        name: &str,
        site: &Node,
        slot: Option<&EffectSlot>,
    ) -> Option<(u64, usize)> {
        if let Some(entry) = self.scoped_family(name, site, slot) {
            return Some(entry);
        }
        // A host act of a bundled module has no name in the shared table.
        let own = |slot: &EffectSlot| matches!(slot, EffectSlot::Known(key) if key == name);
        if !slot.is_none_or(own) {
            return None;
        }
        // Linked authored families can be found only through the resolved
        // source table above, not the entry's raw registration spelling.
        let local = self
            .names
            .get(name)
            .copied()
            .filter(|(parent, _)| !self.authored(*parent));
        if local.is_none() {
            match name {
                "net_err" => return self.names.get(net::ERROR).copied(),
                "process_err" => return self.names.get(SystemOp::Process.error()).copied(),
                "http_err" => return self.names.get(SystemOp::Http.error()).copied(),
                "env_err" => return self.names.get(SystemOp::Environment.error()).copied(),
                _ => (),
            }
        }
        if let Some((source, id, arity)) = self.imports.get(name)
            && (local.is_none() || site.ancestors().last().as_ref() == Some(source))
        {
            return Some((*id, *arity));
        }
        local
    }

    // An ambiguous name also denotes one, so its use reports that.
    pub(in super::super) fn names_effect(&self, name: &str, site: &Node) -> bool {
        let slot = self.modules.slot(name, site);
        slot.is_some_and(EffectSlot::is_effect) || self.family_at(name, site, slot).is_some()
    }

    pub(super) fn has_operation(&self, parent: u64, key: &str) -> bool {
        self.by_parent[&parent].contains_key(key)
    }

    pub(super) fn members(&mut self, parent: u64, entries: HashMap<String, usize>) {
        if entries.len() > 1 {
            let mut keys: Box<[_]> = entries.values().map(|&i| self.ops[i].mark.op).collect();
            keys.sort_unstable();
            Rc::make_mut(&mut self.siblings).insert(parent, keys);
        }
        self.by_parent.insert(parent, entries);
    }

    // The export is another spelling of the same operation, not a
    // family or a new operation. Leave row lookup on the family table.
    pub(in super::super) fn publish_operation(
        &mut self,
        path: &'static str,
        name: &str,
        id: usize,
    ) {
        self.operation_exports
            .entry(path)
            .or_default()
            .insert(name.to_owned(), id);
    }

    fn exported_operation(&self, path: &str, name: &str) -> Option<usize> {
        self.operation_exports.get(path)?.get(name).copied()
    }

    pub(in super::super) fn operation_pattern(
        &self,
        pat: &Node,
        owner: Option<&str>,
    ) -> Check<(usize, Node)> {
        let mut path = pat.children().peekable();
        let head = path
            .next()
            .filter(|n| n.kind() == K::IdentifierPattern)
            .ok_or_else(|| unsupported(pat))?;
        let qualified = path.peek().is_some_and(|n| n.kind() == K::PatternPathTail);
        let (owner_id, op) = match path.next_if(|n| n.kind() == K::PatternPathTail) {
            Some(tail) => linked::member(
                identifier(&head)?,
                tail,
                std::iter::from_fn(|| path.next_if(|n| n.kind() == K::PatternPathTail)),
            )?,
            None => (
                owner.ok_or_else(|| unsupported(pat))?.to_owned(),
                head.clone(),
            ),
        };
        let arg = path
            .next()
            .filter(|n| matches!(n.kind(), K::PatternCallTail | K::PatternMlApplicationTail))
            .ok_or_else(|| unsupported(pat))?;
        if path.next().is_some() {
            return Err(unsupported(pat));
        }
        let name = identifier(&op)?;
        let authored = self
            .family(&owner_id, &op)
            .is_some_and(|(parent, _)| self.authored(parent));
        let written = if authored {
            // A resolved source family cannot fall back to a bundled
            // export when a member is absent or outside its band.
            Ok(self.operation(&owner_id, &name, &op)?)
        } else {
            match qualified
                .then(|| self.exported_operation(&owner_id, &name))
                .flatten()
            {
                Some(id) => Ok(Some(id)),
                None => self.operation(&owner_id, &name, &op),
            }
        };
        let linked = self.lexical_arm_exports.get(pat).map(|key| {
            let (scope, leaf) = key.rsplit_once("::")?;
            self.exported_operation(scope, leaf)
        });
        // A linked public export can spell an operation without giving
        // its module a family. Only use the exact linked key if no
        // written operation resolved; a conflicting ID still rejects.
        let reexport = if qualified && owner.is_none() {
            linked.flatten()
        } else {
            None
        };
        let id = match (written, reexport) {
            (Ok(Some(id)), _) | (Ok(None), Some(id)) => id,
            (Err(err), Some(id)) if matches!(err.cause, Cause::Unknown(_)) => id,
            (Ok(None), None) => return Err(error(&head, Cause::Unknown(owner_id))),
            (Err(err), _) => return Err(err),
        };
        if linked.is_some_and(|linked_id| linked_id != Some(id)) {
            return Err(error(&op, Cause::InvalidHandler));
        }
        Ok((id, arg))
    }

    pub(in super::super) fn operation(
        &self,
        owner: &str,
        label: &str,
        site: &Node,
    ) -> Check<Option<usize>> {
        let Some((parent, _)) = self.family(owner, site) else {
            let issue = self.unknown_family(owner.to_owned(), site);
            return match issue.cause {
                Cause::Ambiguous(_) => Err(issue),
                _ => Ok(None),
            };
        };
        self.by_parent[&parent]
            .get(label)
            .copied()
            .filter(|id| self.operation_visible(parent, *id, site))
            .map(Some)
            .ok_or_else(|| error(site, Cause::Unknown(label.into())))
    }

    /// Whether a program declares the act, rather than the library.
    fn authored(&self, parent: u64) -> bool {
        self.script_acts
            .get(&parent)
            .is_some_and(|act| matches!(act.access, Access::Band(Some(_))))
    }

    fn operation_visible(&self, parent: u64, id: usize, site: &Node) -> bool {
        self.local_operations
            .get(&id)
            .is_none_or(|root| site.ancestors().last().as_ref() == Some(root))
            && self.script_acts.get(&parent).is_none_or(|act| {
                !act.operations.contains(&id) || act.access.reaches(site, &self.modules.bands)
            })
    }

    pub(super) fn method_visible(&self, parent: u64, name: &str, site: &Node) -> bool {
        self.script_acts.get(&parent).is_none_or(|act| {
            !act.methods.contains(name) || act.access.reaches(site, &self.modules.bands)
        })
    }

    pub(in super::super) fn monomorphic_unit_value(&self, id: usize) -> bool {
        let signature = &self.ops[id];
        signature.input == Ty::Unit
            && signature.family.is_none()
            && !matches!(signature.output, Ty::Local(_) | Ty::Param(_))
            && !self.is_error_variant(id)
    }

    pub(in super::super) fn strict_operation(
        &self,
        id: usize,
        owner: &str,
        site: &Node,
    ) -> Option<(rows::Operation, rows::Payload, rows::Payload)> {
        let sig = &self.ops[id];
        let (_, arity) = self.family(owner, site)?;
        if arity != 0 && sig.family.is_none() && !self.instances.contains_key(&sig.mark.parent) {
            return None;
        }
        // Short names are safe only when lookup reaches the same declaration.
        let short = owner.rsplit("::").next()?;
        let label = if let Some(path) = self.labels.get(&sig.mark.parent) {
            path
        } else if self
            .scoped_family(short, site, self.modules.slot(short, site))
            .or_else(|| self.names.get(short).copied())
            .or_else(|| self.family(short, site))
            .is_some_and(|(id, _)| id == sig.mark.parent)
        {
            short
        } else {
            owner
        };
        let op = rows::Operation {
            parent: sig.mark.parent,
            op: sig.mark.op,
            name: label.into(),
        };
        Some((op, sig.input.payload()?, sig.output.payload()?))
    }

    pub(in super::super) fn row_handler(&self, t: &Rc<Template>) -> Option<rows::Handler> {
        let mut handler = self.row_arms(t)?;
        handler.origin = Some(t.clone());
        Some(handler)
    }

    pub(in super::super) fn family_members(&self, parent: u64) -> Vec<usize> {
        let mut ids = self.by_parent[&parent]
            .values()
            .copied()
            .collect::<Vec<_>>();
        ids.sort_unstable();
        ids
    }

    pub(in super::super) fn row_family(&self, id: usize) -> Option<Arc<rows::Family>> {
        self.ops[id].family.clone()
    }

    pub(in super::super) fn local_loop(&self, t: &Template) -> Option<Box<rows::Handler>> {
        t.queue.as_ref()?;
        self.row_arms(t).map(Box::new)
    }

    fn row_arms(&self, t: &Template) -> Option<rows::Handler> {
        if (!t.parameters.unary() && t.queue.is_none()) || t.wrap.is_some() || t.result.is_some() {
            return None;
        }
        let values = t
            .arms
            .values
            .iter()
            .map(Arm::row_arm)
            .collect::<Option<_>>()?;
        let mut operations = Vec::with_capacity(t.arms.operations.len());
        for (i, arm, k) in &t.arms.operations {
            let sig = &self.ops[*i];
            operations.push(rows::Clause {
                family: sig.family.clone(),
                key: (sig.mark.parent, sig.mark.op),
                arm: arm.row_arm()?,
                k: k.clone(),
                payload: sig.input.payload()?,
                reply: sig.output.payload()?,
            });
        }
        Some(rows::Handler {
            origin: None,
            queue: match &t.queue {
                Some(entry) => Some(rows::Queue {
                    function: entry.function.clone(),
                    state: entry.queue.clone(),
                    reply: self.ops[entry.operation].output.payload()?,
                }),
                None => None,
            },
            position: t.position,
            input: match t.ty {
                Some(t) => Some(t.payload()?),
                None => None,
            },
            values,
            operations,
        })
    }

    pub(in super::super) fn inline_handler(&self, block: &Node) -> Check<Option<rows::Handler>> {
        self.inline_handler_with_permission(block, &Permission::Glob)
    }

    pub(in super::super) fn inline_handler_with_permission(
        &self,
        block: &Node,
        permission: &Permission,
    ) -> Check<Option<rows::Handler>> {
        Ok(self.row_arms(&self.arms(block, permission)?))
    }

    pub(in super::super) fn keys(&self, parent: u64) -> impl Iterator<Item = (u64, u64)> + '_ {
        self.by_parent[&parent]
            .values()
            .map(move |&i| (parent, self.ops[i].mark.op))
    }

    pub(in super::super) fn row_name(eff: &Node) -> Check<(String, usize)> {
        let mut name = identifier(eff)?;
        let mut parts = eff.children().peekable();
        while let Some(tail) = parts.next_if(|n| n.kind() == K::TypePathTail) {
            name.push_str("::");
            name.push_str(&identifier(&tail)?);
        }
        Ok((name, parts.count()))
    }

    // §§4.6, 5.1. Validate the named entry of a written callback field
    // before instantiating its variables. The bundled specialized family
    // also permits an omitted argument list, as in permission().
    pub(in super::super) fn check_field_family(
        &self,
        entry: &Node,
        name: String,
        count: usize,
    ) -> Check<()> {
        let (parent, arity) = self
            .family(&name, entry)
            .ok_or_else(|| self.unknown_family(name, entry))?;
        if let Some(instance) = self.instances.get(&parent) {
            if count != 0 && count != instance.len() {
                return Err(mismatch(entry));
            }
        } else if count != arity {
            return Err(unsupported(entry));
        }
        Ok(())
    }

    // §7.3. A bare row parameter grants no named permissions. Its
    // occurrences travel through the callback's latent port (§5.5b).
    pub(in super::super) fn row_parameter(row: &Node) -> bool {
        one(row, K::TypeExpression)
            .is_ok_and(|item| item.first_child().is_none() && acts::variable(&item).is_ok())
    }

    pub(in super::super) fn permission(&self, row: &Node) -> Check<Permission> {
        let mut ids = Vec::new();
        for eff in row.children() {
            if eff.kind() != K::TypeExpression {
                return Err(unsupported(&eff));
            }
            let (name, count) = Self::row_name(&eff)?;
            if name == "_" && eff.first_child().is_none() && row.children().count() == 1 {
                return Ok(Permission::Glob);
            }
            let (parent, arity) = self
                .family(&name, &eff)
                .ok_or_else(|| self.unknown_family(name, &eff))?;
            if let Some(instance) = self.instances.get(&parent) {
                specialization::check(&eff, count, instance)?;
                ids.push(parent);
                continue;
            }
            if count != arity {
                return Err(unsupported(&eff));
            }
            for arg in eff.children().skip_while(|c| c.kind() == K::TypePathTail) {
                if arg.kind() != K::TypeApplyArgument {
                    return Err(unsupported(&arg));
                }
                let t = one(&arg, K::TypeExpression)?;
                if t.first_child().is_some() || identifier(&t)? != "_" {
                    return Err(unsupported(&t));
                }
            }
            ids.push(parent);
        }
        Ok(Permission::Only(ids))
    }

    pub(in super::super) fn template(
        &self,
        params: &[bindings::Param],
        bound: &std::collections::HashSet<String>,
        body: &Node,
        result: Option<&Node>,
        types: &declarations::Scope,
    ) -> Check<Option<Template>> {
        self.handler(params, body, result, types, None, bound)
    }

    pub(super) fn handler(
        &self,
        params: &[bindings::Param],
        body: &Node,
        result: Option<&Node>,
        types: &declarations::Scope,
        owner: Option<&str>,
        bound: &std::collections::HashSet<String>,
    ) -> Check<Option<Template>> {
        let Ok(chain) = condition::body(body.clone()) else {
            return Ok(None);
        };
        if chain
            .last_child()
            .is_some_and(|n| n.kind() == K::WithBodyTail)
        {
            return self.initialized(params, &chain, result, types, owner);
        }
        let Ok(catch) = strip(&chain).and_then(|n| one(&n, K::CatchExpression)) else {
            return Ok(None);
        };
        let [target, block] = children(&catch, [K::CatchScrutinee, K::CatchBlock])?;
        let Ok(name) = strip(&one(&target, K::OperatorChain)?).and_then(|n| one_value_name(&n))
        else {
            return Ok(None);
        };
        let param = identifier(&name)?;
        let Some((index, node)) = params.iter().enumerate().find_map(|(i, p)| {
            let bindings::Param::Pattern { node, .. } = p else {
                return None;
            };
            let id = node.first_child()?;
            (id.kind() == K::IdentifierPattern && identifier(&id).ok()? == param)
                .then_some((i, node))
        }) else {
            return Ok(None);
        };
        // A value-only catch on an ordinary parameter is a match. It
        // cannot intercept a computation passed by the caller (§5.5).
        let annotation = node.children().nth(1);
        let computation = annotation
            .as_ref()
            .and_then(|ann| one(ann, K::TypeExpression).ok())
            .and_then(|ty| rows::annotation(&ty))
            .is_some();
        if !computation
            && !block.children().any(|arm| {
                arm.children()
                    .nth(1)
                    .is_some_and(|k| k.kind() == K::Pattern)
            })
        {
            return Ok(None);
        }
        let annotation = annotation.ok_or_else(|| error(node, Cause::InvalidHandler))?;
        let (permission, ty) = self.handler_signature(&annotation, types)?;
        let mut spec = self.scoped_arms(&block, &permission, owner)?;
        spec.argument_row = rows::annotation(&one(&annotation, K::TypeExpression)?);
        spec.parameters = state::Parameters::new(params, index, bound, &param);
        spec.ty = ty;
        spec.result = result.cloned();
        Ok(Some(spec))
    }

    pub(super) fn handler_signature(
        &self,
        annotation: &Node,
        types: &declarations::Scope,
    ) -> Check<(Permission, Option<Ty>)> {
        let ty = one(annotation, K::TypeExpression)?;
        let mut fields = ty.children().peekable();
        let row = fields
            .next_if(|n| n.kind() == K::BracketRow)
            .ok_or_else(|| error(&ty, Cause::InvalidHandler))?;
        let permission = self.permission(&row)?;
        let arg = fields.next_if(Ty::argument);
        if fields.next().is_some() {
            return Err(unsupported(&ty));
        }
        let ty = if arg.is_none()
            && (product::value_variable(&ty).is_some() || identifier(&ty)? == "_")
        {
            None
        } else {
            Some(Ty::read(types, &ty, arg)?)
        };
        Ok((permission, ty))
    }

    pub(super) fn arms(&self, block: &Node, permission: &Permission) -> Check<Template> {
        self.scoped_arms(block, permission, None)
    }

    pub(super) fn scoped_arms(
        &self,
        block: &Node,
        permission: &Permission,
        owner: Option<&str>,
    ) -> Check<Template> {
        let mut values = Vec::new();
        let mut operations = Vec::new();
        for arm in block
            .children()
            .filter(|n| n.kind() != K::CatchArmSeparator)
        {
            if arm.kind() != K::CatchArm {
                return Err(unsupported(&arm));
            }
            let mut nodes = arm.children().peekable();
            let pat = nodes
                .next_if(|c| c.kind() == K::Pattern)
                .ok_or_else(|| unsupported(&arm))?;
            let k = nodes.next_if(|c| c.kind() == K::Pattern);
            let guard = nodes
                .next_if(|c| c.kind() == K::CatchGuard)
                .map(|n| one(&n, K::OperatorChain))
                .transpose()?;
            let body = nodes.next().ok_or_else(|| unsupported(&arm))?;
            if nodes.next().is_some() {
                return Err(unsupported(&arm));
            }
            let Some(k) = k else {
                values.push(Arm {
                    pattern: Some(pat),
                    guard,
                    body: Body::User(body),
                });
                continue;
            };
            let k = identifier(&one(&k, K::IdentifierPattern)?)?;
            let (id, arg) = self.operation_pattern(&pat, owner)?;
            let sig = &self.ops[id];
            if !permission.allows(sig.mark.parent) {
                return Err(error(&pat, Cause::InvalidHandler));
            }
            let pattern = if arg.first_child().is_none() {
                acts::empty_call(&arg)?;
                if sig.input != Ty::Unit {
                    return Err(mismatch(&arg));
                }
                None
            } else {
                let pattern = one(&arg, K::Pattern)?;
                sig.payload.check_defaults(&pattern)?;
                Some(pattern)
            };
            operations.push((
                id,
                Arm {
                    pattern,
                    guard,
                    body: Body::User(body),
                },
                k,
            ));
        }
        Ok(Template::inline(Rc::new(Arms { values, operations })))
    }
}

impl Template {
    // The arms may outlive one application but each installation of
    // an inline catch gets a distinct Template (see emit::finish_action).
    pub(super) fn inline(arms: Rc<Arms>) -> Self {
        Self {
            argument_row: None,
            position: None,
            definition: None,
            queue: None,
            parameters: Default::default(),
            wrap: None,
            ty: None,
            result: None,
            arms,
        }
    }
}

impl Ty {
    pub(super) fn argument(n: &Node) -> bool {
        matches!(n.kind(), K::ParenthesizedTypeGroup | K::TypeApplyArgument)
    }

    // A comma-free group around a scalar or unit is the same atom.
    // Keep products, arrows and type variables in their existing paths.
    fn grouped_atom(types: &declarations::Scope, group: &Node) -> Option<Self> {
        let mut group = group.clone();
        while group.kind() == K::ParenthesizedTypeGroup && !product::comma(&group) {
            let item = one(&group, K::TypeExpression).ok()?;
            if types.aliases.unit(&item) {
                return Some(Self::Unit);
            }
            if tokens(&item).next().is_none() {
                group = one(&item, K::ParenthesizedTypeGroup).ok()?;
            } else if atomic(&item) && tokens(&item).map(|t| t.kind()).eq([K::Identifier]) {
                return types
                    .aliases
                    .primitive_at(&item, &identifier(&item).ok()?)
                    .map(Self::Scalar);
            } else {
                break;
            }
        }
        None
    }

    fn signature(
        types: &declarations::Scope,
        ty: &Node,
        arg: Option<Node>,
        params: &mut HashMap<String, Parameter>,
        locals: &mut HashMap<String, usize>,
    ) -> Check<Self> {
        if arg.is_none()
            && let Ok(name) = acts::variable(ty)
        {
            if let Some(param) = params.get_mut(&name) {
                return Ok(Self::Param(param.slot(ParameterKind::Value, ty)?));
            }
            let next = locals.len();
            return Ok(Self::Local(*locals.entry(name).or_insert(next)));
        }
        Self::read(types, ty, arg)
    }

    pub(super) fn read(types: &declarations::Scope, ty: &Node, arg: Option<Node>) -> Check<Self> {
        if let Some(group) = arg {
            if group.kind() == K::TypeApplyArgument {
                return lists::element_type(types, ty, &group).map(Ty::List);
            }
            acts::empty_call(&group)?;
            if tokens(ty).next().is_some() {
                return Err(unsupported(ty));
            }
            return Ok(Ty::Unit);
        }
        if !tokens(ty).map(|t| t.kind()).eq([K::Identifier]) {
            return Err(unsupported(ty));
        }
        let name = identifier(ty)?;
        if has_path(ty) {
            // Only an alias gives a path the meaning of a scalar.
            return match types.aliases.linked_scalar_name(ty, &name) {
                Some("unit") => Ok(Ty::Unit),
                scalar => scalar
                    .and_then(Base::from_name)
                    .map(Ty::Scalar)
                    .ok_or_else(|| unsupported(ty)),
            };
        }
        if types.aliases.canonical_at(ty, &name) == "unit" {
            return Ok(Ty::Unit);
        }
        if name == "path"
            && let Some(id) = types.path_layout
        {
            return Ok(Self::Path(id));
        }
        if name == "never" {
            return Ok(Ty::Never);
        }
        types
            .aliases
            .primitive_at(ty, &name)
            .map(Ty::Scalar)
            .ok_or_else(|| unsupported(ty))
    }
}
