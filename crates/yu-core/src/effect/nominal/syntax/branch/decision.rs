//! §3.7 and §3c.5. Lift the arm collection once, with the scrutinee
//! in its argument slot. A recursive operation is an ordinary call.
//! See Fresh.Interval.UnionFlow.Again.
use super::super::{declarations, expressions::argument, identifier, label_name};
use super::{
    Cause, Diagnostic, Expr, Function, K, Name, Node, Prelude, Scope, Value, error, methods, one,
    unsupported,
};
use crate::{
    interval::Base,
    recursive::branch::{Op, Union},
};
use std::collections::HashMap;

pub(in super::super) mod pattern;
use pattern::Pattern;

pub(in super::super) struct Case {
    pub label: Option<Node>,
    pub subject: Node,
    pub block: Node,
}

impl Case {
    pub(in super::super) fn read(n: &Node) -> Result<Self, Diagnostic> {
        let mut parts = n.children().peekable();
        let label = parts.next_if(|x| x.kind() == K::CaseLabel);
        let subject = parts
            .next_if(|x| x.kind() == K::CaseScrutinee)
            .ok_or_else(|| unsupported(n))?;
        let block = parts
            .next_if(|x| x.kind() == K::CaseBlock)
            .ok_or_else(|| unsupported(n))?;
        if parts.next().is_some() {
            return Err(unsupported(n));
        }
        Ok(Self {
            label,
            subject: one(&subject, K::OperatorChain)?,
            block,
        })
    }

    fn scalar_arms(&self, types: &declarations::Scope) -> Result<Vec<Arm>, Diagnostic> {
        let arms = self
            .block
            .children()
            .filter(|n| n.kind() != K::CaseArmSeparator)
            .map(|n| Arm::read(types, n, self.label.is_none()))
            .collect::<Result<Vec<_>, _>>()?;
        pattern::cover(
            &self.block,
            arms.iter().map(|a| (&a.pat, a.guard.is_some())),
        )?;
        Ok(arms)
    }

    // Preserve the direct two-way Boolean branch and enum dispatch.
    pub(super) fn ordered(&self, types: &declarations::Scope) -> Result<bool, Diagnostic> {
        if self.label.is_some() {
            return Ok(true);
        }
        let mut bits = [false; 2];
        for arm in self.block.children().filter(|n| n.kind() == K::CaseArm) {
            let Some(pat) = arm.first_child() else {
                return Err(unsupported(&arm));
            };
            if pat.children().any(|n| {
                matches!(
                    n.kind(),
                    K::PatternAlternationTail
                        | K::PatternAliasTail
                        | K::ParenthesizedPattern
                        | K::PatternTypeAnnotation
                )
            }) {
                return Ok(true);
            }
            if let Ok(id) = one(&pat, K::IdentifierPattern) {
                let name = identifier(&id)?;
                if !matches!(name.as_str(), "true" | "false") {
                    return Ok(types.resolve(&id, None)?.is_none());
                }
                if std::mem::replace(&mut bits[usize::from(name == "true")], true)
                    || arm.children().any(|part| {
                        matches!(
                            part.kind(),
                            K::CaseGuard
                                | K::IndentedStatementBlock
                                | K::BracedStatementBlockExpression
                        )
                    })
                {
                    return Ok(true);
                }
            } else {
                return Ok(pat
                    .first_child()
                    .is_some_and(|h| matches!(h.kind(), K::IntegerPattern | K::RangePattern)));
            }
        }
        Ok(bits != [true, true])
    }
}

struct Arm {
    pat: Pattern,
    guard: Option<Node>,
    body: Node,
    annotation: Option<Base>,
}

impl Arm {
    fn read(types: &declarations::Scope, arm: Node, typed: bool) -> Result<Self, Diagnostic> {
        let mut ns = arm.children().peekable();
        let pat = ns
            .next_if(|x| x.kind() == K::Pattern)
            .ok_or_else(|| unsupported(&arm))?;
        let guard = ns
            .next_if(|x| x.kind() == K::CaseGuard)
            .map(|g| one(&g, K::OperatorChain))
            .transpose()?;
        let body = ns.next().ok_or_else(|| unsupported(&arm))?;
        if ns.next().is_some() {
            return Err(unsupported(&arm));
        }
        let (pat, annotation) = match if typed {
            pattern::case_annotation(types, &pat)?
        } else {
            None
        } {
            Some((pat, base, _)) => (pat, Some(base)),
            None => (Pattern::read(types, &pat)?, None),
        };
        Ok(Self {
            pat,
            guard,
            body,
            annotation,
        })
    }
}

impl<A> Scope<'_, A> {
    pub(super) fn again(
        &mut self,
        head: &Node,
        field: &Node,
        arg: &Node,
    ) -> Result<Expr<A>, Diagnostic> {
        let label = if field.kind() == K::FieldTail && identifier(field)? == "again" {
            label_name(head)
        } else if head.kind() == K::IdentifierExpression
            && identifier(head)? == "again"
            && !self
                .locals
                .iter()
                .flat_map(|(names, _)| names)
                .any(|x| x == "again")
            && !self.has_name("again")
            && self
                .external
                .as_ref()
                .is_none_or(|caller| matches!((caller.read)("again", head), Ok(None)))
            && field.kind() == K::MlArgument
        {
            label_name(&one(&argument(field)?, K::IdentifierExpression)?)
        } else {
            None
        }
        .ok_or_else(|| unsupported(head))?;
        let &(_, target) = self
            .labels
            .iter()
            .rev()
            .find(|(name, _)| *name == label)
            .ok_or_else(|| error(head, Cause::UnhandledLabel(label)))?;
        Ok(Expr::Call(target, Box::new(self.expr(&argument(arg)?)?)))
    }

    pub(super) fn lift_case(&mut self, case: &Case) -> Result<usize, Diagnostic> {
        self.lift_arms(case, case.scalar_arms(self.types)?)
    }

    fn lift_arms(&mut self, case: &Case, arms: Vec<Arm>) -> Result<usize, Diagnostic> {
        let offset = self.lifted.len();
        let address = self.base + offset;
        self.lifted.push(None);
        if let Some(label) = &case.label {
            self.labels.push((
                label_name(label).ok_or_else(|| unsupported(label))?,
                address,
            ));
        }
        let mut rows = Vec::with_capacity(arms.len());
        let mut bindings = Vec::new();
        for mut arm in arms {
            // Every ascription constrains the argument, even when the arm
            // is dead. Only this arm reads the possibly widened copy.
            let slot = if let Some(base) = arm.annotation {
                bindings.push(Expr::Ascribe(Union::atom(base), Box::new(Expr::Read(0))));
                bindings.len()
            } else {
                0
            };
            self.locals
                .push((std::mem::take(&mut arm.pat.binders), slot));
            let mut gate = arm.pat.test();
            if let Some(condition) = arm.guard {
                // The failure continuation appears only once, even with a guard.
                gate = Expr::Branch(
                    Box::new(gate),
                    Box::new(self.expr(&condition)?),
                    Box::new(Expr::Literal(Value::Bit(false))),
                );
            }
            rows.push((gate, self.expr(&super::condition::body(arm.body)?)?));
            self.locals.pop();
        }
        if case.label.is_some() {
            self.labels.pop();
        }
        // A bottom result retains every arm's constraints, even below a
        // wildcard. Integer.no_fallthrough excludes this leaf at runtime.
        let dead = Expr::Abort(Box::new(Expr::Literal(Value::Text(
            "unreachable case".into(),
        ))));
        let body = Expr::Select(rows, Box::new(dead));
        self.lifted[offset] = Some((Function { bindings, body }, case.block.clone()));
        Ok(address)
    }
}

pub(in super::super) enum Import {
    Literal(Value),
    Capture(usize),
    Function(usize),
}

impl From<Import> for Name {
    fn from(x: Import) -> Name {
        match x {
            Import::Literal(v) => Name::Literal(v),
            Import::Function(i) => Name::Function(i),
            Import::Capture(i) => Name::Capture(i),
        }
    }
}

pub(super) type Lookup<'a> = dyn Fn(&str, &Node) -> Result<Option<Import>, Diagnostic> + 'a;

pub(super) struct Caller<'a> {
    pub read: &'a Lookup<'a>,
    pub handles_atom: &'a dyn Fn(&Node) -> bool,
}

pub(in super::super) enum Dispatch {
    Lifted(Vec<(Function, Node)>),
    Caller { covered: bool },
}

impl Prelude {
    pub(in super::super) fn script_case(
        &self,
        case: &Case,
        types: &declarations::Scope,
        base: usize,
        read: &Lookup<'_>,
        handles_atom: &dyn Fn(&Node) -> bool,
    ) -> Result<Dispatch, Diagnostic> {
        let in_place =
            |d: &Diagnostic| case.label.is_none() && matches!(d.cause, Cause::Unsupported(_));
        let arms = match case.scalar_arms(types) {
            Err(d) if in_place(&d) => return Ok(Dispatch::Caller { covered: false }),
            other => other?,
        };
        let mut scope = Scope {
            lib: self,
            types,
            layouts: HashMap::new(),
            lifted: Vec::new(),
            base,
            methods: &methods::Methods::default(),
            read_action: super::condition::scalar_block,
            order: None,
            names: HashMap::new(),
            functions: None,
            locals: Vec::new(),
            labels: Vec::new(),
            external: Some(Caller { read, handles_atom }),
        };
        // Captured arguments, resumes and effectful procedures can require
        // the caller's frame. Retain the coverage check from scalar_arms.
        match scope.lift_arms(case, arms) {
            Err(d) if in_place(&d) => return Ok(Dispatch::Caller { covered: true }),
            other => other?,
        };
        Ok(Dispatch::Lifted(
            scope
                .lifted
                .into_iter()
                .map(|x| x.expect("resolved case body"))
                .collect(),
        ))
    }
}
