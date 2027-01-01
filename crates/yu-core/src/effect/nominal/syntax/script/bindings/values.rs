//! Evidence for §4.7. Read the declaration that the head refers to.
//! A pure result row alone cannot distinguish a call from a partial.
use super::*;
use crate::inference::{Instantiation, ValuePrefix};

/// A single spine even for parentheses around an intermediate call.
/// No arguments are executed while establishing the value restriction.
pub(in super::super) struct Application {
    pub head: Node,
    pub arguments: smallvec::SmallVec<[Node; 2]>,
}

impl Application {
    pub(in super::super) fn path_len(&self) -> usize {
        self.arguments
            .iter()
            .take_while(|n| n.kind() == K::PathTail)
            .count()
    }

    pub(in super::super) fn read(body: &Node) -> Option<Self> {
        let mut chain = body.clone();
        let mut arguments = smallvec::SmallVec::new();
        loop {
            // The backwards walk already visits the head. An empty
            // recovery node can share its identity with a sibling at the
            // same offset. Keep the old first-occurrence rule in that case.
            let mut head = chain.last_child()?;
            loop {
                if head.text_range().is_empty() {
                    let first = chain.first_child()?;
                    if first == head {
                        head = first;
                        break;
                    }
                }
                let Some(previous) = head.prev_sibling() else {
                    break;
                };
                arguments.push(head);
                head = previous;
            }
            if head.kind() != K::ParenthesizedExpression {
                arguments.reverse();
                return Some(Self { head, arguments });
            }
            if !has_tokens(&head, [K::LParen, K::RParen]) {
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
            position: env.position,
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
    pub position: Option<usize>,
    pub is_bound: &'a dyn Fn(&str) -> bool,
    pub named: &'a Named<'a>,
}

pub(in super::super) enum Qualified<'a> {
    Binding(&'a Data, Option<String>),
    Member(ValuePrefix),
}

impl<'a> Values<'a, '_> {
    // Select the binding before counting applications. Lexical modules
    // take precedence over implicit companions as in an ordinary call.
    pub(in super::super) fn qualified(&self, head: &Node, path: &[Node]) -> Option<Qualified<'a>> {
        let d = self.driver;
        let name = identifier(head).ok()?;
        if let Some(key) = d.linked_path_key(self.position, &name, head, path).ok()? {
            return Some(Qualified::Binding(d.linked_value(&key)?, Some(key)));
        }
        let (first, rest) = path.split_first()?;
        let (owner, leaf) = linked::member(name, first.clone(), rest.iter().cloned()).ok()?;
        let name = identifier(&leaf).ok()?;
        if let Some(sig) = d
            .attached
            .results
            .member(&owner, &name, head, &d.attached.bands)
        {
            return Some(Qualified::Member(ValuePrefix::new(
                sig.inputs.iter().map(|_| true),
            )));
        }
        if let Some(value) = d.qualified(&owner, &name, head) {
            return Some(Qualified::Binding(value, None));
        }
        // A generated error handler is a value until its single call.
        d.effects.catalog.error_handler(&owner, &name, head)?;
        Some(Qualified::Member(ValuePrefix::new(std::iter::once(true))))
    }

    pub(in super::super) fn classify(&self, call: &Application) -> Option<Instantiation> {
        let (path, args) = call.arguments.split_at(call.path_len());
        if !path.is_empty() {
            let prefix = match self.qualified(&call.head, path)? {
                Qualified::Binding(value, _) => {
                    if args.is_empty() && !matches!(value, Data::Computation(_)) {
                        return Some(Instantiation::Fresh);
                    }
                    self.driver.remaining_prefix(value)?
                }
                Qualified::Member(prefix) => prefix,
            };
            return self.apply(prefix, 0, args);
        }
        let (prefix, supplied) = match call.head.kind() {
            K::IdentifierExpression => {
                let name = identifier_text(&call.head).ok()?;
                if let Some(v) = (self.named)(&name, &call.head) {
                    v
                } else {
                    let sig = self
                        .driver
                        .attached
                        .results
                        .imported(self.driver, self.position, &name, &call.head)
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

// ReturnedArguments.width_iff. Count the consecutive ordinary
// parameters available to a single dispatch. Enter a nested lambda
// only when constructing it is the entire body of the previous one.
pub(in super::super) fn returned_width(mut value: &Data) -> usize {
    // The weak keys still run on every supply in the selected arm.
    while let Data::Restricted(_, inner) = value {
        value = inner;
    }
    let strict = |p: &Param| match p {
        Param::Unit => true,
        Param::Pattern {
            node,
            optional_record: false,
            computation: false,
            binds_only: known,
            ..
        } => *known.get_or_init(|| binds_only(node)),
        _ => false,
    };
    let (mut current, mut skip, mut width) = match value {
        Data::Lambda(_, node, start) => (node.clone(), *start, 0),
        Data::Function(_) | Data::Partial(_) => {
            let Some((def, start)) = value.definition() else {
                return 0;
            };
            let params = &def.params[start..];
            let n = params.iter().take_while(|p| strict(p)).count();
            if n != params.len()
                || def.result.is_some()
                || !def.clauses.is_empty()
                || def.local_loop.is_some()
            {
                return n;
            }
            let Some(body) = direct_lambda(&def.body) else {
                return n;
            };
            (body, 0, n)
        }
        _ => return 0,
    };
    loop {
        for param in lambda::parameters(&current).skip(skip) {
            if let lambda::Parameter::Pattern(p) = param
                && !strict(&Param::read(p))
            {
                return width;
            }
            width += 1;
        }
        let Some(body) = current.last_child().and_then(|body| direct_lambda(&body)) else {
            return width;
        };
        current = body;
        skip = 0;
    }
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
            K::OperatorChain
                if node
                    .green()
                    .children()
                    .filter_map(|c| c.into_node())
                    .nth(1)
                    .is_some() =>
            {
                Application::read(node).and_then(|call| self.classify(&call))
                    == Some(Instantiation::Fresh)
            }
            // The preceding guard ruled out a second operand.
            K::OperatorChain => node.first_child().is_some_and(|n| self.is_value(&n)),
            K::MlArgument => single(node).is_ok_and(|n| self.is_value(&n)),
            K::LambdaExpression | K::IntegerLiteral | K::FloatLiteral => true,
            K::IdentifierExpression => {
                spellings(&node.green()).all(|(kind, _)| kind != K::SigilIdentifier)
                    && identifier_text(node).is_ok_and(|id| (self.is_bound)(&id))
            }
            K::StringLiteral => !node
                .green()
                .children()
                .filter_map(rowan::NodeOrToken::into_node)
                .any(|n| n.kind() == K::StringInterpolation.into()),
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

#[test]
fn backwards_application_preserves_grouping_and_empty_head_identity() {
    let lib = Prelude::standard().unwrap();
    let root = lib.surface("((f x) y z) w".into()).unwrap().root;
    let chain = root
        .descendants()
        .find(|n| n.kind() == K::OperatorChain)
        .unwrap();
    let call = Application::read(&chain).unwrap();
    assert_eq!(identifier(&call.head).unwrap(), "f");
    assert_eq!(
        call.arguments
            .iter()
            .map(|n| n.text().to_string().trim().to_owned())
            .collect::<Vec<_>>(),
        ["x", "y", "z", "w"]
    );

    let empty = rowan::GreenNode::new(K::IdentifierExpression.into(), []);
    let chain = Node::new_root(rowan::GreenNode::new(
        K::OperatorChain.into(),
        [
            rowan::NodeOrToken::Node(empty.clone()),
            rowan::NodeOrToken::Node(empty),
        ],
    ));
    let call = Application::read(&chain).unwrap();
    assert_eq!(call.head.index(), 0);
    assert!(call.arguments.is_empty());
}
