//! Local binding sugar (§3c.6) with the standard library resolved
//! explicitly. The callable field, operation marks, arm code and escape
//! are obtained from declarations, never selected by spelling here.
use super::{
    Cause, Diagnostic, K, Node, Prelude,
    acts::{Factory, Ty},
    error,
    expressions::constant,
    one, unsupported,
};
use crate::{
    effect::{
        Value,
        field::{Field, Return, callbacks::Body},
        fold::{Arm, Atom, Fold, Source, Table},
    },
    fatal::Exit,
    interval::{Base, Problem, Solution, Term},
    mono,
};
use std::{collections::HashSet, sync::Arc};

mod direct;
mod index;
mod surface;
use surface::{binding, lookup};

/// Names supplied by the outer desugaring environment.
pub struct Bindings<'a> {
    pub family: &'a str,
    pub handler: &'a str,
    pub factory: &'a str,
    pub reader: &'a str,
}

/// One checked initializer and its exported unary function.
pub struct Program {
    pub initial: mono::Value,
    pub image: mono::Image,
    pub solution: Solution,
    pub visits: usize,
}

pub struct Scope<'a> {
    prelude: &'a Prelude,
    handler_name: &'a str,
    handler: &'a Table,
    factory: &'a Factory,
    field: Field,
    reader: &'a str,
    abort: &'a Arc<str>,
    center: u64,
}

impl Prelude {
    /// Resolve the two handlers and the field implementation once.
    /// The caller supplies the ambient interval slot for the stored value.
    pub fn local(&self, names: Bindings<'_>, center: u64) -> Result<Scope<'_>, Cause> {
        let family = self
            .exports
            .acts
            .get(names.family)
            .ok_or_else(|| Cause::Unknown(names.family.into()))?;
        let (handler_name, handler) = family
            .handlers
            .get_key_value(names.handler)
            .ok_or_else(|| Cause::Unknown(names.handler.into()))?;
        let factory = family
            .factories
            .get(names.factory)
            .ok_or_else(|| Cause::Unknown(names.factory.into()))?;
        let object = self
            .exports
            .structures
            .get(&factory.owner)
            .ok_or_else(|| Cause::Unknown(factory.owner.clone()))?;
        let (name, reader) = object
            .readers
            .get_key_value(names.reader)
            .ok_or_else(|| Cause::Unknown(names.reader.into()))?;
        let escapes = self
            .exports
            .acts
            .get(&reader.family)
            .ok_or_else(|| Cause::Unknown(reader.family.clone()))?;
        let escape = escapes
            .operations
            .get(&reader.escape)
            .ok_or_else(|| Cause::Unknown(reader.escape.clone()))?;
        let catch = escapes
            .handlers
            .get(&reader.handler)
            .ok_or_else(|| Cause::Unknown(reader.handler.clone()))?;

        // The proof of escape_read uses the actual field implementation.
        // A callback type alone cannot guarantee that the callback runs.
        if !handler.has_state
            || catch.has_state
            || escape.input != Ty::Param
            || escape.output != Ty::Never
            || catch.arms.get(&escape.mark) != Some(&Arm::Finish(Source::Arg))
            || catch.arms.contains_key(&factory.load)
            || reader.field != factory.field
        {
            return Err(Cause::InvalidHandler);
        }
        let effects = [factory.load.clone(), factory.save.clone()].into();
        let field = object
            .construct(&factory.field, Term::Hole(center), effects)
            .map_err(Cause::Field)?;
        let mut implementation = field.effects.callback().clone();
        implementation
            .fixed
            .extend([factory.load.clone(), factory.save.clone()]);
        if field.result != Return::Unit
            || !field.effects.result().admits(&implementation)
            || field
                .effects
                .project([escape.mark.clone()].into())
                .is_none()
        {
            return Err(Cause::InvalidConstruction);
        }
        Ok(Scope {
            prelude: self,
            handler_name,
            handler: &handler.arms,
            factory,
            field,
            reader: name,
            abort: &reader.abort,
            center,
        })
    }
}

impl Scope<'_> {
    // The script projection expands &label::run to a private cell.
    // This entry point compiles the explicit handler itself. Keep its
    // checked source call while retaining normal validation and the
    // projected tree for the other local forms.
    fn parse_local(&self, text: Arc<str>) -> Result<Node, Diagnostic> {
        let prepared = self.prelude.script_syntax(text, None, None, |_| {})?;
        let source = Node::new_root(prepared.0.green().clone());
        let projected = Prelude::prepared_surface(prepared)?.root;
        if let Ok(call) = one(&source, K::OperatorChain)
            && self.explicit(&call).is_ok()
        {
            return Ok(source);
        }
        Ok(projected)
    }

    /// Specialize a closed local program. An abort is generated code,
    /// never a type diagnostic or a request to a surrounding handler.
    pub fn specialize(
        &self,
        text: Arc<str>,
        target: Term,
        problem: Problem,
    ) -> Result<Exit<Program>, Diagnostic> {
        let root = self.parse_local(text)?;
        let first = root.children().next().ok_or_else(|| unsupported(&root))?;
        if first.kind() == K::BindingStatement && direct::plain(&first) {
            return self.direct(&root, target, problem);
        }
        if first.kind() == K::OperatorChain {
            match first.children().next().map(|n| n.kind()) {
                Some(K::ListExpression) => {
                    return self.prelude.subscript(&root, self.center, target, problem);
                }
                Some(K::IdentifierExpression) if root.children().nth(1).is_none() => {
                    if let Ok(msg) = super::prelude::abort_message(&first) {
                        return closed(&root, problem, Exit::Abort(msg));
                    }
                }
                _ => {}
            }
        }
        if matches!(first.kind(), K::EnumDeclaration | K::UseDeclaration)
            || first.kind() == K::BindingStatement
                && first
                    .children()
                    .next()
                    .and_then(|h| one(&h, K::Pattern).ok())
                    .is_some_and(|p| p.children().nth(1).is_some())
        {
            let mut batch = self.prelude.case_entries(&root, [target], problem)?;
            return Ok(batch.entries.pop().unwrap().map(|e| Program {
                initial: e.input,
                image: e.image,
                solution: batch.solution,
                visits: 1,
            }));
        }
        self.stateful(&root, target, problem).map(Exit::Return)
    }

    /// Collect the initializer, every callback and the final read in
    /// one problem. Emission is conditional on a common solution and
    /// on the absence of a forwarded request.
    pub fn compile(
        &self,
        text: Arc<str>,
        target: Term,
        problem: Problem,
    ) -> Result<Program, Diagnostic> {
        self.stateful(&self.parse_local(text)?, target, problem)
    }

    fn stateful(
        &self,
        root: &Node,
        target: Term,
        mut problem: Problem,
    ) -> Result<Program, Diagnostic> {
        let mut rest = root.children();
        let first = rest.next().ok_or_else(|| unsupported(root))?;
        let mut single = None;
        let (name, expr) = if first.kind() == K::OperatorChain {
            if rest.next().is_some() {
                return Err(unsupported(root));
            }
            let (name, expr, body) = self.explicit(&first)?;
            if let Ok(block) = one(&body, K::BracedStatementBlockExpression) {
                rest = block.children();
            } else {
                single = Some(body);
            }
            (name, expr)
        } else {
            binding(&first, '$')?
        };
        let mut lines = single
            .into_iter()
            .chain(rest)
            .filter(|n| n.kind() != K::BlockStatementSeparator)
            .peekable();
        let (initial, base) = match constant(&expr)? {
            Value::Int(i) => (mono::Value::Num(i.into()), Base::Int),
            Value::Bit(b) => (mono::Value::Bit(b), Base::Bool),
            _ => return Err(unsupported(&expr)),
        };
        let mut names = HashSet::from([name]);
        let mut fold = Fold::new(self.handler);
        let center = Term::Hole(self.center);
        problem
            .inequalities
            .push((Term::Atom(base), center.clone()));
        while let Some(line) = lines.next() {
            let line = if line.kind() == K::Statement {
                let mut contents = line.children();
                let inner = contents.next().ok_or_else(|| unsupported(&line))?;
                if contents.next().is_some() {
                    return Err(unsupported(&line));
                }
                inner
            } else {
                line
            };
            if lines.peek().is_none() {
                self.read(&line, &names)?;
                problem.inequalities.push((center, target));
                fold.send(&self.factory.load, Some(Atom::Unit));
                let visits = fold.visits();
                let result = fold
                    .finish()
                    .map_err(|e| error(&line, Cause::Unhandled(e.mark)))?;
                let solution = problem
                    .prepare()
                    .ok_or_else(|| error(root, Cause::InconsistentTypes))?;
                let image = result.image(&initial).ok_or_else(|| unsupported(&line))?;
                return Ok(Program {
                    initial,
                    image,
                    solution,
                    visits,
                });
            }
            if line.kind() == K::BindingStatement {
                let (name, rhs) = binding(&line, '&')?;
                lookup(&one(&rhs, K::IdentifierExpression)?, '&', &names)?;
                if !names.insert(name.clone()) {
                    return Err(error(&line, Cause::Duplicate(name)));
                }
                continue;
            }
            let body = self.update(&line, &names)?;
            body.constrain(&self.field, &mut problem);
            fold.send(&self.factory.load, Some(Atom::Unit));
            fold.send(
                &self.factory.save,
                match body {
                    Body::Input => None,
                    Body::Int(x) => Some(Atom::Int(x)),
                    Body::Bit(b) => Some(Atom::Bit(b)),
                },
            );
        }
        Err(unsupported(root))
    }
}

fn literal(expr: &Node, expected: Term, problem: &mut Problem) -> Result<Atom, Diagnostic> {
    let (base, value) = match constant(expr)? {
        Value::Int(x) => (Base::Int, Atom::Int(x)),
        Value::Bit(x) => (Base::Bool, Atom::Bit(x)),
        _ => return Err(unsupported(expr)),
    };
    problem.inequalities.push((Term::Atom(base), expected));
    Ok(value)
}

fn closed(root: &Node, problem: Problem, result: Exit<Atom>) -> Result<Exit<Program>, Diagnostic> {
    let solution = problem
        .prepare()
        .ok_or_else(|| error(root, Cause::InconsistentTypes))?;
    Ok(result.map(|atom| {
        let initial = mono::Value::Num(0.into());
        let image = atom.image(&initial).expect("scalar literal");
        Program {
            initial,
            image,
            solution,
            visits: 1,
        }
    }))
}
