//! Evidence for §4.7. Read the declaration that the head refers to.
//! A pure result row alone cannot distinguish a call from a partial.
use super::*;
use crate::inference::{Instantiation, ValuePrefix};

impl Driver<'_> {
    pub(in super::super) fn application_mode(&self, env: &Env, body: &Node) -> Instantiation {
        self.stages(env, body).unwrap_or(Instantiation::Shared)
    }

    fn stages(&self, env: &Env, body: &Node) -> Option<Instantiation> {
        let chain = super::super::super::expressions::strip(body).ok()?;
        let mut parts = chain.children();
        let head = parts.next()?;
        let is_bound = |name: &str| !matches!(env.get(name), Some(Data::Computation(_)));
        let callee = match head.kind() {
            K::IdentifierExpression => {
                let id = identifier(&head).ok()?;
                env.get(&id)
                    .or_else(|| self.lookup_global(env, &id, &head).ok().flatten())?
            }
            K::ParenthesizedExpression => {
                let literal = one(&one(&head, K::OperatorChain).ok()?, K::LambdaExpression).ok()?;
                return self.parameter_stages(lambda_prefix(&literal, 0), 0, parts, is_bound);
            }
            _ => return None,
        };
        let mut origin = callee;
        while let Data::Restricted(key, value) = origin {
            if self.weak.mode(*key) == Instantiation::Shared {
                return None;
            }
            origin = value;
        }
        let params = match origin {
            Data::Function(def) => &def.params[..],
            Data::Partial(p) => &p.target().params[p.next..],
            Data::Handler(spec, bound) => {
                let start = bound.as_ref().map_or(0, |b| b.next);
                if let Some(k) = bound.as_ref().and_then(|b| b.weak)
                    && self.weak.mode(k) == Instantiation::Shared
                {
                    return None;
                }
                &spec.definition.as_ref()?.params[start..]
            }
            Data::Lambda(_, node, start) => {
                return self.parameter_stages(lambda_prefix(node, *start), 0, parts, is_bound);
            }
            _ => return None,
        };
        self.parameter_stages(value_prefix(params), 0, parts, is_bound)
    }

    pub(in super::super) fn parameter_stages(
        &self,
        prefix: ValuePrefix,
        mut supplied: usize,
        parts: impl Iterator<Item = Node>,
        is_bound: impl Fn(&str) -> bool,
    ) -> Option<Instantiation> {
        let mut values = true;
        for tail in parts {
            match tail.kind() {
                K::MlArgument | K::ColonApplicationTail => {
                    values &= is_value(&single(&tail).ok()?, &is_bound);
                    supplied += 1;
                }
                K::CallTail => {
                    let args = apply::Arguments::read(&tail).ok()?;
                    supplied += usize::from(
                        args.named_end > 0
                            || args.items.is_empty()
                            || self.call_plans.get(&tail) == Some(&true),
                    );
                    for (name, arg) in args.items {
                        values &= is_value(&arg, &is_bound);
                        supplied += usize::from(name.is_none());
                    }
                }
                _ => return None,
            }
        }
        Some(prefix.application(supplied, values))
    }
}

fn binds_only(node: &Node) -> bool {
    let mut pure = true;
    binders::with_defaults(node, |_, _| pure = false).is_ok() && pure
}

pub(in super::super) fn value_prefix(params: &[Param]) -> ValuePrefix {
    ValuePrefix::new(params.iter().map(|p| match p {
        Param::Unit => true,
        Param::Pattern { node, .. } => binds_only(node),
    }))
}

pub(in super::super) fn lambda_prefix(node: &Node, start: usize) -> ValuePrefix {
    ValuePrefix::new(lambda::parameters(node).skip(start).map(|p| match p {
        lambda::Parameter::Pattern(n) => binds_only(&n),
        lambda::Parameter::Name(_) => true,
    }))
}

fn is_value(node: &Node, is_bound: &impl Fn(&str) -> bool) -> bool {
    match node.kind() {
        K::OperatorChain | K::MlArgument => single(node).is_ok_and(|n| is_value(&n, is_bound)),
        K::LambdaExpression | K::IntegerLiteral | K::FloatLiteral => true,
        K::IdentifierExpression => {
            tokens(node).all(|t| t.kind() != K::SigilIdentifier)
                && identifier(node).is_ok_and(|id| is_bound(&id))
        }
        K::StringLiteral => !node.children().any(|n| n.kind() == K::StringInterpolation),
        K::ParenthesizedExpression => node.children().all(|c| is_value(&c, is_bound)),
        K::ListExpression => node.first_child().is_none(),
        K::BracedStatementBlockExpression if product::record_literal(node) => node
            .children()
            .filter(|n| n.kind() != K::BlockStatementSeparator)
            .all(|s| product::entry(&s).is_ok_and(|(_, rhs)| is_value(&rhs, is_bound))),
        _ => false,
    }
}
