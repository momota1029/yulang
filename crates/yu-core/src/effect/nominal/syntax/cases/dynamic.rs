//! Specialize a resolved function for an input representation before
//! its caller supplies a tag, payload or other actual argument.
use super::{
    Action, Cause, Diagnostic, Field, K, Kinds, Message, Node, Plan, Prelude, Problem, Scope,
    Solution, Term, definition, runtime, unsupported,
};
use crate::{
    effect::{fold::Atom, nominal::Key},
    mono::{Image, Scalar},
};
use runtime::{Route, Tag};
use std::{ops::Range, sync::Arc};

pub struct Function {
    pub(super) scope: Scope,
    pub(super) name: String,
    pub(super) plan: Plan<Message>,
    range: Range<usize>,
}

pub struct Compiled {
    pub solution: Solution,
    pub image: runtime::Image,
}

impl Prelude {
    /// Accept local enum declarations and imports followed by exactly
    /// one case function. The loaded function retains no syntax tree.
    pub fn case_function(&self, text: Arc<str>) -> Result<Function, Diagnostic> {
        let root = self.parse(text)?;
        let mut lines = root.children();
        let function = self.function_prefix(&root, &mut lines)?;
        if let Some(extra) = lines.next() {
            return Err(unsupported(&extra));
        }
        Ok(function)
    }

    pub(super) fn function_prefix(
        &self,
        root: &Node,
        lines: &mut impl Iterator<Item = Node>,
    ) -> Result<Function, Diagnostic> {
        let mut scope = Scope::child(self.exports.clone());
        let binding = loop {
            let n = lines.next().ok_or_else(|| unsupported(root))?;
            if !matches!(n.kind(), K::EnumDeclaration | K::UseDeclaration) {
                break n;
            }
            scope.declare(&n)?;
        };
        let (name, plan) = definition::resolve(&scope, &binding)?;
        let r = binding.text_range();
        Ok(Function {
            scope,
            name,
            plan,
            range: usize::from(r.start())..usize::from(r.end()),
        })
    }
}

impl Function {
    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn key(&self, tag: &str) -> Option<Key> {
        self.scope.constructor(self.plan.owner, tag)
    }

    pub fn unreachable(&self) -> &[Range<usize>] {
        &self.plan.unreachable
    }

    pub(super) fn diagnostic(&self, cause: Cause) -> Diagnostic {
        Diagnostic {
            range: self.range.clone(),
            cause,
            constructor: None,
            operation: None,
            shape: None,
            origins: None,
            source: None,
        }
    }

    pub(super) fn check_arity(&self, params: usize, args: usize) -> Result<(), Diagnostic> {
        if params == self.plan.params.len() && args == self.plan.args.len() {
            Ok(())
        } else {
            Err(self.diagnostic(Cause::Arity))
        }
    }

    /// Parameters follow declaration order. Arguments exclude the enum.
    /// `target` can contain any ambient interval variables.
    pub fn specialize(
        &self,
        params: &[Scalar],
        args: &[Scalar],
        target: Term,
        mut problem: Problem,
    ) -> Result<Compiled, Diagnostic> {
        self.check_arity(params.len(), args.len())?;
        let plan = &self.plan;
        let mut kinds = plan.fixed;
        require(&mut kinds, params, &plan.params);
        require(&mut kinds, args, &plan.args);
        kinds.constrain(&mut problem, target);
        let solution = problem
            .prepare()
            .ok_or_else(|| self.diagnostic(Cause::InconsistentTypes))?;
        Ok(Compiled {
            solution,
            image: self.emit(params, args),
        })
    }

    pub(super) fn emit(&self, params: &[Scalar], args: &[Scalar]) -> runtime::Image {
        let plan = &self.plan;
        let layout = self.scope.layout(plan.owner).1;
        let mut tags = Vec::with_capacity(layout.len());
        let mut code = Image {
            code: Vec::new(),
            entries: Vec::new(),
        };
        for (tag, &field) in layout.iter().enumerate() {
            let payload = field.map(|i| params[i]);
            let route = match plan.action(tag) {
                Action::Abort(msg) => Route::Abort(msg.clone()),
                Action::Payload => append(
                    &mut code,
                    Some(Field::Payload),
                    payload.expect("unary"),
                    Atom::Input,
                ),
                Action::Arg(i) => append(&mut code, Some(Field::Arg(*i)), args[*i], Atom::Input),
                Action::Int(n) => append(&mut code, None, Scalar::Int, Atom::Int(*n)),
                Action::Bit(b) => append(&mut code, None, Scalar::Int, Atom::Bit(*b)),
            };
            tags.push(Tag { payload, route });
        }
        runtime::Image {
            owner: plan.owner,
            args: args.to_vec(),
            tags,
            code,
        }
    }
}

fn require(kinds: &mut Kinds, actual: &[Scalar], used: &[bool]) {
    for (kind, &needed) in actual.iter().zip(used) {
        if needed {
            match kind {
                Scalar::Int => kinds.int = true,
                Scalar::Bool => kinds.bit = true,
            }
        }
    }
}

fn append(code: &mut Image, input: Option<Field>, kind: Scalar, atom: Atom) -> Route {
    let entry = code.entries.len();
    let label = entry as u64;
    let (body, signature) = atom.definition(kind, label).expect("scalar case");
    code.code.push((label, body));
    code.entries.push(signature);
    Route::Return { input, entry }
}
