//! §3.7 and §3c.5. Lift the arm collection once, with the scrutinee
//! in its argument slot. A recursive operation is an ordinary call.
//! See Fresh.Interval.UnionFlow.Again.
use super::super::{declarations, expressions::argument, identifier, label_name};
use super::{
    Cause, Diagnostic, Expr, Function, K, Name, Node, Prelude, Scope, Value, error, methods, one,
    unsupported,
};
use crate::recursive::branch::Op;
use std::collections::HashMap;

mod pattern;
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
}

impl Arm {
    fn read(types: &declarations::Scope, arm: Node) -> Result<Self, Diagnostic> {
        let mut ns = arm.children().peekable();
        let pat = ns
            .next_if(|x| x.kind() == K::Pattern)
            .ok_or_else(|| unsupported(&arm))?;
        let guard = ns
            .next_if(|x| x.kind() == K::CaseGuard)
            .map(|g| one(&g, K::OperatorChain))
            .transpose()?;
        let body = super::condition::body(ns.next().ok_or_else(|| unsupported(&arm))?)?;
        if ns.next().is_some() {
            return Err(unsupported(&arm));
        }
        Ok(Self {
            pat: Pattern::read(types, &pat)?,
            guard,
            body,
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
            && !self.locals.iter().any(|x| x == "again")
            && !self.names.contains_key("again")
            && self.external.is_none_or(|read| read("again").is_none())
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
        let arms = case
            .block
            .children()
            .filter(|n| n.kind() != K::CaseArmSeparator)
            .map(|n| Arm::read(self.types, n))
            .collect::<Result<Vec<_>, _>>()?;
        pattern::cover(
            &case.block,
            arms.iter().map(|a| (&a.pat, a.guard.is_some())),
        )?;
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
        for arm in arms {
            self.locals.push(arm.pat.binder());
            let mut gate = arm.pat.test();
            if let Some(condition) = arm.guard {
                // The failure continuation appears only once, even with a guard.
                gate = Expr::Branch(
                    Box::new(gate),
                    Box::new(self.expr(&condition)?),
                    Box::new(Expr::Literal(Value::Bit(false))),
                );
            }
            rows.push((gate, self.expr(&arm.body)?));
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
        self.lifted[offset] = Some((
            Function {
                bindings: vec![],
                body,
            },
            case.block.clone(),
        ));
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

pub(super) type Lookup<'a> = dyn Fn(&str) -> Option<Import> + 'a;

impl Prelude {
    pub(in super::super) fn script_case(
        &self,
        case: &Case,
        base: usize,
        read: &Lookup<'_>,
    ) -> Result<Vec<(Function, Node)>, Diagnostic> {
        let mut scope = Scope {
            at: None,
            lib: self,
            types: &self.exports,
            layouts: HashMap::new(),
            lifted: Vec::new(),
            base,
            methods: &methods::Methods::default(),
            read_action: super::condition::scalar_block,
            order: None,
            names: HashMap::new(),
            locals: Vec::new(),
            labels: Vec::new(),
            external: Some(read),
        };
        scope.lift_case(case)?;
        Ok(scope
            .lifted
            .into_iter()
            .map(|x| x.expect("resolved case body"))
            .collect())
    }
}
