//! Evidence for §4.7. Read the declaration that the head refers to.
//! A pure result row alone cannot distinguish a call from a partial.
use super::*;
use crate::inference::{Instantiation, ValuePrefix};

/// A single spine even for parentheses around an intermediate call.
/// No arguments are executed while establishing the value restriction.
pub(in super::super) struct Application {
    pub head: Node,
    pub arguments: Vec<Node>,
}

impl Application {
    pub(in super::super) fn read(body: &Node) -> Option<Self> {
        let mut chain = body.clone();
        let mut arguments = Vec::new();
        loop {
            let head = chain.first_child()?;
            let mut part = chain.last_child()?;
            while part != head {
                let previous = part.prev_sibling()?;
                arguments.push(part);
                part = previous;
            }
            if head.kind() != K::ParenthesizedExpression {
                arguments.reverse();
                return Some(Self { head, arguments });
            }
            if !tokens(&head).map(|t| t.kind()).eq([K::LParen, K::RParen]) {
                return None;
            }
            chain = one(&head, K::OperatorChain).ok()?;
        }
    }
}

impl Driver<'_> {
    pub(in super::super) fn application_mode(&self, env: &Env, body: &Node) -> Instantiation {
        let Some(call) = Application::read(body) else {
            return Instantiation::Shared;
        };
        self.with_value_scope(env, |scope| scope.classify(&call))
            .unwrap_or(Instantiation::Shared)
    }

    pub(in super::super) fn initializer_is_value(&self, env: &Env, body: &Node) -> bool {
        self.with_value_scope(env, |scope| scope.is_value(body))
    }

    fn with_value_scope<A>(&self, env: &Env, query: impl FnOnce(Values<'_, '_>) -> A) -> A {
        query(Values {
            driver: self,
            is_bound: &|name| !matches!(env.get(name), Some(Data::Computation(_))),
            named: &|name, head| {
                let value = env
                    .get(name)
                    .or_else(|| self.lookup_global(env, name, head).ok().flatten())?;
                self.remaining_prefix(value).map(|p| (p, 0))
            },
        })
    }

    pub(in super::super) fn remaining_prefix(&self, callee: &Data) -> Option<ValuePrefix> {
        let mut origin = callee;
        while let Data::Restricted(key, value) = origin {
            if self.weak.mode(*key) == Instantiation::Shared {
                return None;
            }
            origin = value;
        }
        let params = match origin {
            Data::Function(def) => &def.params[..],
            Data::OpenMember(p) => {
                return Some(ValuePrefix::new((p.supplied.len()..p.arity).map(|_| true)));
            }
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
                return Some(lambda_prefix(node, *start));
            }
            _ => return None,
        };
        Some(value_prefix(params))
    }
}

// A declaration supplies its original stages. A local alias also
// records how many of those stages have already bound arguments.
type Named<'a> = dyn Fn(&str, &Node) -> Option<(ValuePrefix, usize)> + 'a;

pub(in super::super) struct Values<'a, 'lib> {
    pub driver: &'a Driver<'lib>,
    pub is_bound: &'a dyn Fn(&str) -> bool,
    pub named: &'a Named<'a>,
}

impl Values<'_, '_> {
    pub(in super::super) fn classify(&self, call: &Application) -> Option<Instantiation> {
        if let [path, rest @ ..] = call.arguments.as_slice()
            && path.kind() == K::PathTail
            && let Some(sig) = self
                .driver
                .attached
                .results
                .member(&identifier(&call.head).ok()?, &identifier(path).ok()?)
        {
            let prefix = ValuePrefix::new(sig.inputs.iter().map(|_| true));
            return self.apply(prefix, 0, rest);
        }
        let (prefix, supplied) = match call.head.kind() {
            K::IdentifierExpression => {
                let name = identifier(&call.head).ok()?;
                if let Some(v) = (self.named)(&name, &call.head) {
                    v
                } else {
                    let sig = self
                        .driver
                        .attached
                        .results
                        .imported(self.driver, None, &name, &call.head)
                        .ok()??;
                    (ValuePrefix::new(sig.inputs.iter().map(|_| true)), 0)
                }
            }
            K::LambdaExpression => (lambda_prefix(&call.head, 0), 0),
            _ => return None,
        };
        self.apply(prefix, supplied, &call.arguments)
    }

    pub(in super::super) fn apply(
        &self,
        prefix: ValuePrefix,
        mut supplied: usize,
        arguments: &[Node],
    ) -> Option<Instantiation> {
        let mut values = true;
        for tail in arguments {
            match tail.kind() {
                K::MlArgument | K::ColonApplicationTail => {
                    values &= self.is_value(&single(tail).ok()?);
                    supplied += 1;
                }
                K::CallTail => {
                    let args = apply::Arguments::read(tail).ok()?;
                    supplied += usize::from(
                        args.named_end > 0
                            || args.items.is_empty()
                            || self.driver.decisions.call_plans.get(tail) == Some(&true),
                    );
                    for (name, arg) in args.items {
                        values &= self.is_value(&arg);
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
        Param::Pattern {
            node,
            binds_only: known,
            ..
        } => *known.get_or_init(|| binds_only(node)),
    }))
}

pub(in super::super) fn lambda_prefix(node: &Node, start: usize) -> ValuePrefix {
    ValuePrefix::new(lambda::parameters(node).skip(start).map(|p| match p {
        lambda::Parameter::Pattern(n) => binds_only(&n),
        lambda::Parameter::Name(_) => true,
    }))
}

impl Values<'_, '_> {
    pub(in super::super) fn is_value(&self, node: &Node) -> bool {
        match node.kind() {
            K::OperatorChain if node.children().nth(1).is_some() => {
                Application::read(node).and_then(|call| self.classify(&call))
                    == Some(Instantiation::Fresh)
            }
            K::OperatorChain | K::MlArgument => single(node).is_ok_and(|n| self.is_value(&n)),
            K::LambdaExpression | K::IntegerLiteral | K::FloatLiteral => true,
            K::IdentifierExpression => {
                tokens(node).all(|t| t.kind() != K::SigilIdentifier)
                    && identifier(node).is_ok_and(|id| (self.is_bound)(&id))
            }
            K::StringLiteral => !node.children().any(|n| n.kind() == K::StringInterpolation),
            K::ParenthesizedExpression => node.children().all(|c| self.is_value(&c)),
            K::ListExpression => node.first_child().is_none(),
            K::BracedStatementBlockExpression if product::record_literal(node) => node
                .children()
                .filter(|n| n.kind() != K::BlockStatementSeparator)
                .all(|s| product::entry(&s).is_ok_and(|(_, rhs)| self.is_value(&rhs))),
            _ => false,
        }
    }
}
