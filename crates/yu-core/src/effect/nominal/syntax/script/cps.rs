//! Direct source execution and the smaller graph used by the comparison tool.
//! No execution or result inspection takes place during lowering.
use super::super::modules::Link;
use super::super::{
    acts, branch::condition, children, expressions, identifier, one, plain_identifier, tokens,
};
use super::{Diagnostic, Entry, K, Node, Prelude, Script, unsupported};
use crate::effect::bytecode::{Key, Op, Term, Word};
use crate::recursive::branch::Value;
use std::{collections::HashMap, sync::Arc};

mod expression;
mod handlers;
mod program;
pub use program::{DebugFrame, DebugProgram, DebugStop, DebugValue, Report, RuntimeError};

/// An immutable checked program. Only the compiler and its private
/// local cache can construct the inner instruction tables.
#[derive(Default)]
pub struct Program(program::Program);
#[doc(hidden)]
pub mod visibility;

mod facts;
pub(super) use facts::{Capture, ErrorValue, EvidenceSite, Facts, Selection};

pub struct Input {
    /// Checked expression graph. In this dialect every application is
    /// strict, and an annotated pair immediately eliminates its operands
    /// with the specified primitive. Never run the bare graph as bytecode.
    pub graph: Term,
    /// Pair cell and eliminator, in strictly increasing address order.
    pub binaries: Vec<(usize, Primitive)>,
    /// Result is a right-nested pair of outputs terminated by unit.
    pub outputs: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Primitive {
    Add,
    Sub,
    Mul,
    Eq,
    Less,
    Greater,
}

#[derive(Debug)]
pub enum Error {
    Script(Diagnostic),
    OutsideSubset(Diagnostic),
}

impl Prelude {
    /// Run the standard front end once, then translate the very same tree.
    /// Keep the Script as an independent oracle for the experimental tool.
    pub fn compile_cps_input(&self, text: Arc<str>) -> Result<(Script, Input), Error> {
        self.compile_cps_input_at(text, None)
    }

    /// Resolve imports and report diagnostics relative to the CLI entry.
    /// Check the whole script before admitting any CPS execution.
    pub fn compile_cps_input_at(
        &self,
        text: Arc<str>,
        file: Option<&std::path::Path>,
    ) -> Result<(Script, Input), Error> {
        let (script, root) = self.cps_root(text, file, None)?;
        let input = Builder::new(self)
            .script(&root)
            .map_err(Error::OutsideSubset)?;
        Ok((script.expect("comparison image"), input))
    }

    /// Compile the checked surface directly to a reusable register program.
    /// The standard script is available for independent differential tests.
    pub fn compile_cps_at(
        &self,
        text: Arc<str>,
        file: Option<&std::path::Path>,
    ) -> Result<(Script, Program), Error> {
        let mut result = None;
        let (script, _) = self.cps_root(text, file, Some(Target::Compare(&mut result)))?;
        let program = result
            .expect("register selection")
            .map_err(Error::OutsideSubset)?;
        Ok((script.expect("comparison image"), program))
    }

    /// Compile a fresh image with statement locations and live variable names.
    pub fn compile_debug_at(
        &self,
        text: Arc<str>,
        file: &std::path::Path,
    ) -> Result<DebugProgram, Error> {
        let mut result = None;
        self.cps_root(text, Some(file), Some(Target::Debug(&mut result)))?;
        result
            .expect("debug image selection")
            .map_err(Error::OutsideSubset)
    }

    /// Run all source checks, then lower directly. No need to prepare
    /// a separate interpreter, its call plans, or its exported types.
    pub fn compile_cps_program_at(
        &self,
        text: Arc<str>,
        file: Option<&std::path::Path>,
    ) -> Result<Program, Error> {
        self.compile_cps_with_lock(
            text,
            file,
            #[cfg(not(target_family = "wasm"))]
            None,
        )
    }

    fn cps_root(
        &self,
        text: Arc<str>,
        file: Option<&std::path::Path>,
        target: Option<Target<'_>>,
    ) -> Result<(Option<Script>, Node), Error> {
        self.cps_root_with_lock(
            text,
            file,
            target,
            #[cfg(not(target_family = "wasm"))]
            None,
        )
    }

    #[doc(hidden)]
    pub fn compile_cps_with_lock(
        &self,
        text: Arc<str>,
        file: Option<&std::path::Path>,
        #[cfg(not(target_family = "wasm"))] lock: Option<&mut super::super::realm::Lock>,
    ) -> Result<Program, Error> {
        let mut result = None;
        self.cps_root_with_lock(
            text,
            file,
            Some(Target::Execute(&mut result)),
            #[cfg(not(target_family = "wasm"))]
            lock,
        )?;
        result
            .expect("register selection")
            .map_err(Error::OutsideSubset)
    }

    fn cps_root_with_lock(
        &self,
        text: Arc<str>,
        file: Option<&std::path::Path>,
        target: Option<Target<'_>>,
        #[cfg(not(target_family = "wasm"))] lock: Option<&mut super::super::realm::Lock>,
    ) -> Result<(Option<Script>, Node), Error> {
        #[cfg(not(target_family = "wasm"))]
        let mut lock = lock;
        let surface = self
            .surface_for_lock(
                text.clone(),
                file,
                #[cfg(not(target_family = "wasm"))]
                lock.as_deref_mut(),
            )
            .map_err(Error::Script)?;
        let root = surface.root.clone();
        let link = self
            .link_with_lock(
                &surface,
                file,
                false,
                None,
                None,
                #[cfg(not(target_family = "wasm"))]
                lock,
            )
            .map_err(Error::Script)?;
        let entry = Entry::new(file, Some(&text));
        let inspection = target.map(super::Inspection::Cps);
        let script = self
            .compile_body(surface, &link, &entry, false, inspection, None, None)
            .map_err(|e| Error::Script(entry.publish(e)))?;
        Ok((script, root))
    }
}

// At the end of shared checking the ordinary image can still be
// finalized. No source check, linking or prior execution is repeated.
pub(super) enum Target<'a> {
    Compare(&'a mut Option<Check<Program>>),
    Execute(&'a mut Option<Check<Program>>),
    Prefer(&'a mut Option<Program>),
    Debug(&'a mut Option<Check<DebugProgram>>),
}

// Only source identity is available to the lowerer. A read of a
// function as a value need not have instantiated its body.
#[derive(Clone, Copy)]
struct Declarations<'a>(&'a super::Env);

impl Declarations<'_> {
    fn contains(self, key: &str) -> bool {
        self.0.get(key).is_some()
    }

    fn position(self, key: &str) -> Option<usize> {
        self.0.get(key)?.row_definition()?.position
    }

    // The checker may have installed a numeric selection on the copy
    // without applying any argument. Never redirect a partial application.
    fn unopened_alias(self, alias: &str, key: &str, facts: &Facts) -> Option<usize> {
        use super::Data;
        let Data::Function(f) = self.0.get(key)? else {
            return None;
        };
        let copy @ (Data::Function(_) | Data::Partial(_)) = self.0.get(alias)? else {
            return None;
        };
        let (g, 0) = copy.definition()? else {
            return None;
        };
        if std::ptr::eq(f.as_ref(), g)
            && f.module_binding
            && !facts.open.contains_key(&f.body)
            && !facts.separate.contains(&f.body)
        {
            f.position
        } else {
            None
        }
    }
}

// Borrow the checked module index only while lowering. The program
// does not retain any checker environments or script slots.
#[derive(Clone, Copy)]
pub(super) struct Source<'a> {
    bundled: &'a super::text::Modules,
    items: Option<&'a [Node]>,
    linked: Option<&'a Link>,
    // Type names retain their defining scope even when execution needs no linked namespace.
    annotation_link: Option<&'a Link>,
    flat: bool,
    declarations: Declarations<'a>,
}

impl<'a> Source<'a> {
    pub(super) fn new(
        items: Option<&'a [Node]>,
        link: Option<&'a Link>,
        bundled: &'a super::text::Modules,
        globals: &'a super::Env,
    ) -> Self {
        Self {
            bundled,
            items,
            linked: link.filter(|l| l.nested_scopes()),
            annotation_link: link,
            flat: link.is_some_and(|l| l.flat),
            declarations: Declarations(globals),
        }
    }
}

impl Target<'_> {
    pub(super) fn needs_script(
        self,
        lib: &Prelude,
        root: &Node,
        source: Source<'_>,
        facts: Facts,
        catalog: &super::effects::Catalog,
    ) -> bool {
        let compare = matches!(self, Self::Compare(_));
        match self {
            Self::Compare(out) | Self::Execute(out) => {
                // Both strict paths keep the same single-source boundary
                // and receive no host capability.
                let strict = Source {
                    items: None,
                    linked: None,
                    // RegisterCalls.linked_entries. A direct compilation
                    // also has one lexical table if the checker did not
                    // need nested scopes. The module pass rules out
                    // shadowing and patterns before deferring a body.
                    flat: source.linked.is_none(),
                    ..source
                };
                *out = Some(Program::compile(lib, root, strict, &facts, None));
                compare
            }
            Self::Debug(out) => {
                *out = Some(DebugProgram::compile(
                    lib,
                    root,
                    source,
                    &facts,
                    catalog.host_catalog(),
                ));
                false
            }
            Self::Prefer(out) => {
                *out = Program::compile(lib, root, source, &facts, catalog.host_catalog()).ok();
                out.is_none()
            }
        }
    }
}

type Check<T> = Result<T, Diagnostic>;

struct Builder<'a> {
    lib: &'a Prelude,
    ops: Vec<Op>,
    binaries: Vec<(usize, Primitive)>,
    families: HashMap<String, HashMap<String, Key>>,
    // Stack of lexical levels for each source name. Anonymous slots shift
    // de Bruijn indices too, without introducing a name.
    names: HashMap<String, Vec<usize>>,
    depth: usize,
}

impl<'a> Builder<'a> {
    fn new(lib: &'a Prelude) -> Self {
        Self {
            lib,
            ops: vec![],
            binaries: vec![],
            families: HashMap::new(),
            names: HashMap::new(),
            depth: 0,
        }
    }

    fn script(mut self, root: &Node) -> Check<Input> {
        let mut bindings = Vec::new();
        let mut outputs = Vec::new();
        for item in root.children() {
            match item.kind() {
                K::ActDeclaration if outputs.is_empty() => self.declare(&item)?,
                K::BindingStatement if outputs.is_empty() => {
                    let (name, rhs) = self.definition(&item)?;
                    bindings.push(rhs);
                    self.push(&name);
                }
                K::OperatorChain => {
                    let parts = item.children().collect::<Vec<_>>();
                    let [head, arg] = parts.as_slice() else {
                        return Err(unsupported(&item));
                    };
                    if head.kind() != K::IdentifierExpression
                        || plain_identifier(head) != Some("say")
                        || self.bound("say")
                    {
                        return Err(unsupported(&item));
                    }
                    outputs.push(self.argument(arg, 0)?);
                }
                _ => return Err(unsupported(&item)),
            }
        }
        if outputs.is_empty() {
            return Err(unsupported(root));
        }
        let n = outputs.len();
        let mut body = self.emit(Op::Lit(Word::Unit));
        for x in outputs.into_iter().rev() {
            body = self.emit(Op::Pair(x, body));
        }
        for rhs in bindings.into_iter().rev() {
            body = self.emit(Op::LetE(rhs, body));
        }
        debug_assert_eq!(body + 1, self.ops.len());
        let term = Term::new(self.ops).map_err(|_| unsupported(root))?;
        Ok(Input {
            graph: term,
            binaries: self.binaries,
            outputs: n,
        })
    }

    fn definition(&mut self, item: &Node) -> Check<(String, usize)> {
        let [header, body] = children(item, [K::BindingHeader, K::BindingBody])?;
        let pat = one(&header, K::Pattern)?;
        let parts = pat.children().collect::<Vec<_>>();
        let [head, rest @ ..] = parts.as_slice() else {
            return Err(unsupported(&pat));
        };
        let name = binder(head)?;
        if self.bound(&name) || self.families.contains_key(&name) || name == "say" {
            return Err(unsupported(head));
        }
        // Only unary formals have a boundary in this experiment.
        let param = if let [tail] = rest {
            if tail.kind() != K::PatternMlApplicationTail {
                return Err(unsupported(tail));
            }
            let name = binder(&one(&one(tail, K::Pattern)?, K::IdentifierPattern)?)?;
            self.push(&name);
            Some(name)
        } else if rest.is_empty() && tokens(&header).any(|t| t.kind() == K::MyKw) {
            None
        } else {
            return Err(unsupported(&header));
        };
        let mut rhs = self.expr(&one(&body, K::OperatorChain)?, 0)?;
        if let Some(param) = param {
            self.pop(&param);
            rhs = self.emit(Op::Lam(rhs));
        }
        Ok((name, rhs))
    }

    fn emit(&mut self, op: Op) -> usize {
        self.ops.push(op);
        self.ops.len() - 1
    }

    fn push(&mut self, name: &str) {
        if name != "_" {
            self.names
                .entry(name.to_owned())
                .or_default()
                .push(self.depth);
        }
        self.depth += 1;
    }

    fn pop(&mut self, name: &str) {
        self.depth -= 1;
        if name != "_" {
            self.names.get_mut(name).unwrap().pop();
        }
    }

    fn bound(&self, name: &str) -> bool {
        self.names.get(name).is_some_and(|v| !v.is_empty())
    }
}

fn binder(node: &Node) -> Check<String> {
    if node.kind() != K::IdentifierPattern {
        return Err(unsupported(node));
    }
    plain_identifier(node)
        .map(str::to_owned)
        .ok_or_else(|| unsupported(node))
}
