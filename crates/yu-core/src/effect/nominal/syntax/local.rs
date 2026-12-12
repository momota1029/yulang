//! Local binding sugar (§3c.6) with the standard library resolved
//! explicitly. The callable field, operation marks, arm code and escape
//! are obtained from declarations, never selected by spelling here.
use super::{
    Cause, Diagnostic, K, Prelude,
    acts::{Factory, Ty},
    error,
    expressions::constant,
    one, parse, unsupported,
};
use crate::{
    effect::{
        Value,
        field::{Field, Return, callbacks::Body},
        fold::{Arm, Atom, Fold, Source, Table},
    },
    interval::{Base, Problem, Solution, Term},
    mono,
};
use std::{collections::HashSet, sync::Arc};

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
            center,
        })
    }
}

impl Scope<'_> {
    /// Collect the initializer, every callback and the final read in
    /// one problem. Emission is conditional on a common solution and
    /// on the absence of a forwarded request.
    pub fn compile(
        &self,
        text: Arc<str>,
        target: Term,
        mut problem: Problem,
    ) -> Result<Program, Diagnostic> {
        let root = parse(text)?;
        let mut rest = root.children();
        let first = rest.next().ok_or_else(|| unsupported(&root))?;
        let mut single = None;
        let (name, expr) = if first.kind() == K::OperatorChain {
            if rest.next().is_some() {
                return Err(unsupported(&root));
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
                    .ok_or_else(|| error(&root, Cause::InconsistentTypes))?;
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
        Err(unsupported(&root))
    }
}
