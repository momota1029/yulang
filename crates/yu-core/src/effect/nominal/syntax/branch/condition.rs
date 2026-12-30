//! The CST keeps an operator chain flat. Group the Boolean conditions
//! of both ordinary expressions and handler arms using imported fixities.
use super::super::{modules::Link, operators::Infix, trivia_kind};
use super::{Diagnostic, K, Node, Prelude, unsupported};
use rowan::Direction::{self, Next, Prev};

// §3.5–6. A block containing one expression has that expression's
// value and introduces no bindings. Preserve every other block for the
// statement elaborator. Never select just the last expression.
pub(in super::super) fn body(node: Node) -> Result<Node, Diagnostic> {
    match node.kind() {
        K::OperatorChain => Ok(node),
        K::IndentedStatementBlock | K::BracedStatementBlockExpression => {
            let mut iter = node
                .children()
                .filter(|n| n.kind() != K::BlockStatementSeparator);
            let statement = iter
                .next()
                .filter(|n| n.kind() == K::Statement)
                .ok_or_else(|| unsupported(&node))?;
            if iter.next().is_some() {
                return Err(unsupported(&node));
            }
            super::one(&statement, K::OperatorChain)
        }
        _ => Err(unsupported(&node)),
    }
}

pub(super) fn scalar_block<A>(
    scope: &mut super::Scope<'_, A>,
    node: &Node,
) -> Result<super::Expr<A>, Diagnostic> {
    let block = super::one(node, K::BracedStatementBlockExpression)?;
    // §3.1. Discarding a trailing comma would turn {x: 1,} into
    // the call x 1 before the product elaborator sees the record.
    if super::super::script::record_literal(&block) {
        return Err(unsupported(&block));
    }
    scope.expr(&body(block)?)
}

pub(in super::super) fn split_if(node: &Node) -> Result<(Node, Node, Node), Diagnostic> {
    let [yes, no] = super::super::children(node, [K::IfArm, K::ElseArm])?;
    let mut parts = yes.children();
    let (Some(test), Some(left), None) = (parts.next(), parts.next(), parts.next()) else {
        return Err(unsupported(&yes));
    };
    let mut other = no.children();
    let (Some(right), None) = (other.next(), other.next()) else {
        return Err(unsupported(&no));
    };
    if test.kind() != K::Condition {
        return Err(unsupported(&test));
    }
    Ok((
        super::one(&test, K::OperatorChain)?,
        body(left)?,
        body(right)?,
    ))
}

pub(in super::super) type Group<'a> = Tree<&'a [Node], &'a Node>;
pub(in super::super) type SavedGroup = Tree<Box<[Node]>, Node>;

pub(in super::super) enum Tree<Nodes, Op> {
    Operand(Nodes),
    Not(Box<Self>),
    Negate(Op, Box<Self>),
    Prelude(Op, Box<Self>, Option<Box<Self>>),
    Declared {
        op: Op,
        lazy: bool,
        left: Box<Self>,
        right: Box<Self>,
    },
    Projection(Op, Box<Self>),
    Binary(Infix, Box<Self>, Box<Self>),
}

impl<'a> Group<'a> {
    /// The first operand, which belongs to the same source as the rest.
    pub fn first(&self) -> Option<&'a Node> {
        match self {
            Self::Operand(nodes) => nodes.first(),
            Self::Not(a)
            | Self::Negate(_, a)
            | Self::Prelude(_, a, _)
            | Self::Declared { left: a, .. }
            | Self::Projection(_, a)
            | Self::Binary(_, a, _) => a.first(),
        }
    }
}

// A pipe can outlive the operator chain only in a partial application.
// Keep the resolved operators and just the left subtree in that case.
impl<N, P> Tree<N, P> {
    fn map<'a, S, T>(&'a self, nodes: fn(&'a N) -> S, op: fn(&'a P) -> T) -> Tree<S, T> {
        let child = |g: &'a Self| Box::new(g.map(nodes, op));
        match self {
            Self::Operand(ns) => Tree::Operand(nodes(ns)),
            Self::Not(a) => Tree::Not(child(a)),
            Self::Negate(p, a) => Tree::Negate(op(p), child(a)),
            Self::Prelude(p, a, b) => Tree::Prelude(op(p), child(a), b.as_deref().map(child)),
            Self::Declared {
                op: p,
                lazy,
                left,
                right,
            } => Tree::Declared {
                op: op(p),
                lazy: *lazy,
                left: child(left),
                right: child(right),
            },
            Self::Projection(p, a) => Tree::Projection(op(p), child(a)),
            Self::Binary(f, a, b) => Tree::Binary(*f, child(a), child(b)),
        }
    }
}

impl<N: AsRef<[Node]>, P: std::borrow::Borrow<Node>> Tree<N, P> {
    // The first operand on the right uniquely identifies a binary node
    // even when several operators belong to a single CST chain.
    pub(in super::super) fn start(&self) -> u32 {
        self.first_node().text_range().start().into()
    }

    pub(in super::super) fn first_node(&self) -> &Node {
        match self {
            Self::Operand(nodes) => &nodes.as_ref()[0],
            Self::Prelude(_, a, Some(_)) | Self::Declared { left: a, .. } => a.first_node(),
            Self::Negate(node, _) | Self::Prelude(node, _, None) | Self::Projection(node, _) => {
                node.borrow()
            }
            Self::Not(child) | Self::Binary(_, child, _) => child.first_node(),
        }
    }

    pub(in super::super) fn save(&self) -> SavedGroup {
        self.map(|ns| ns.as_ref().into(), |op| op.borrow().clone())
    }

    // Only materialize a borrowed subtree at boundaries that take ownership.
    pub(in super::super) fn view(&self) -> Group<'_> {
        self.map(|ns| ns.as_ref(), |op| op.borrow())
    }
}

// §1.5. Only an operator adjacent to all its operands gets the
// stronger precedence. Preserve the two declared powers within a tier.
#[derive(Clone, Copy)]
struct Power<'a> {
    tight: bool,
    declared: &'a [i8],
}

// Keep the raw child index (including trivia and nodes) for the two
// neighbour queries. No separate token cursor is needed for grouping.
fn operator(green: &rowan::GreenNodeData) -> Option<(usize, &str)> {
    use rowan::Language;
    green.children().enumerate().find_map(|(index, child)| {
        let token = child.into_token()?;
        let kind = yu_syntax::YulangLanguage::kind_from_raw(token.kind());
        (!trivia_kind(kind)).then(|| (index, token.text()))
    })
}

// Follow the same edge as Rowan's prev_token / next_token. Use the
// parents we already hold, then inspect the neighbouring green subtree
// without opening a cursor for each level of the operand. An empty edge
// has no token, even if there are more siblings beyond it.
fn adjacent(site: &Node, mut index: usize, direction: Direction) -> bool {
    use rowan::{Language, NodeOrToken};
    for parent in site.ancestors() {
        let green = parent.green();
        let mut edge = match direction {
            Next => green.children().nth(index + 1),
            Prev => index.checked_sub(1).and_then(|j| green.children().nth(j)),
        };
        if edge.is_none() {
            index = parent.index();
            continue;
        }
        while let Some(part) = edge {
            edge = match part {
                NodeOrToken::Token(t) => {
                    return !trivia_kind(yu_syntax::YulangLanguage::kind_from_raw(t.kind()));
                }
                NodeOrToken::Node(node) => match direction {
                    Next => node.children().next(),
                    Prev => node.children().next_back(),
                },
            };
        }
        return false;
    }
    false
}

// Absent trailing components are zero, including with signed components.
fn weaker(left: Power<'_>, right: Power<'_>) -> bool {
    if left.tight != right.tight {
        return right.tight;
    }
    let (lhs, rhs) = (left.declared, right.declared);
    (0..lhs.len().max(rhs.len()))
        .map(|i| lhs.get(i).unwrap_or(&0).cmp(rhs.get(i).unwrap_or(&0)))
        .find(|order| !order.is_eq())
        .is_some_and(|order| order.is_lt())
}

pub(in super::super) fn parse<'a>(
    lib: &Prelude,
    ns: &'a [Node],
    site: &Node,
) -> Result<Group<'a>, Diagnostic> {
    parse_in(lib, None, ns, site)
}

pub(in super::super) fn parse_in<'a>(
    lib: &Prelude,
    link: Option<&Link>,
    ns: &'a [Node],
    site: &Node,
) -> Result<Group<'a>, Diagnostic> {
    let mut rest = ns;
    let g = group(lib, link, &mut rest, None, site)?;
    if let Some(n) = rest.first() {
        return Err(unsupported(n));
    }
    Ok(g)
}

fn group<'a>(
    lib: &Prelude,
    link: Option<&Link>,
    rest: &mut &'a [Node],
    min: Option<Power<'_>>,
    site: &Node,
) -> Result<Group<'a>, Diagnostic> {
    let Some((head, tail)) = rest.split_first() else {
        return Err(unsupported(site));
    };
    let prefix = (head.kind() == K::PrefixOperatorUse).then(|| head.green());
    let mut lhs = if let Some((index, text)) = prefix.as_deref().and_then(operator)
        && (lib.not.contains(text)
            || lib.bodies.prefix(text)
            || lib.projections.contains_key(text)
            || lib.is_negation(text))
    {
        let table = lib.syntax.operators();
        let op = table.definition(text).ok_or_else(|| unsupported(head))?;
        let right = op
            .prefix_right_binding_power()
            .ok_or_else(|| unsupported(head))?;
        *rest = tail;
        let right = Power {
            tight: adjacent(head, index, Next),
            declared: right,
        };
        let argument = Box::new(group(lib, link, rest, Some(right), head)?);
        if lib.bodies.prefix(text) {
            Group::Prelude(head, argument, None)
        } else if lib.projections.contains_key(text) {
            Group::Projection(head, argument)
        } else if lib.not.contains(text) {
            Group::Not(argument)
        } else {
            Group::Negate(head, argument)
        }
    } else {
        let end = rest
            .iter()
            .position(|n| n.kind() == K::InfixOperatorUse)
            .unwrap_or(rest.len());
        if end == 0 {
            return Err(unsupported(head));
        }
        let (atom, tail) = rest.split_at(end);
        *rest = tail;
        Group::Operand(atom)
    };
    while let Some((site, tail)) = rest.split_first() {
        let green = site.green();
        let (index, text) = operator(&green).ok_or_else(|| unsupported(site))?;
        let declared = link.and_then(|link| link.infix(site, text));
        let table;
        let def;
        let (left, right) = if let Some(op) = declared {
            let powers = op.binding_power();
            (
                powers.left().ok_or_else(|| unsupported(site))?.components(),
                powers
                    .right()
                    .ok_or_else(|| unsupported(site))?
                    .components(),
            )
        } else {
            table = lib.syntax.operators();
            def = table.definition(text).ok_or_else(|| unsupported(site))?;
            def.infix_binding_powers()
                .ok_or_else(|| unsupported(site))?
        };
        let tight = adjacent(site, index, Prev) && adjacent(site, index, Next);
        let left = Power {
            tight,
            declared: left,
        };
        let right = Power {
            tight,
            declared: right,
        };
        if min.is_some_and(|p| weaker(left, p)) {
            break;
        }
        *rest = tail;
        let rhs = group(lib, link, rest, Some(right), site)?;
        lhs = if let Some(op) = declared {
            Group::Declared {
                op: site,
                lazy: op.is_lazy(),
                left: Box::new(lhs),
                right: Box::new(rhs),
            }
        } else if lib.bodies.infix(text) {
            Group::Prelude(site, Box::new(lhs), Some(Box::new(rhs)))
        } else {
            Group::Binary(lib.binary_operator(site)?, Box::new(lhs), Box::new(rhs))
        };
    }
    Ok(lhs)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn operator_neighbours_match_rowan_across_trivia_nesting_and_empty_edges() {
        let check = |root: &Node| {
            for site in root.descendants() {
                let token = super::super::super::tokens(&site).next();
                assert_eq!(
                    operator(&site.green()),
                    token.as_ref().map(|t| (t.index(), t.text()))
                );
            }
            for t in root
                .descendants_with_tokens()
                .filter_map(rowan::NodeOrToken::into_token)
            {
                for (dir, neighbour) in [(Prev, t.prev_token()), (Next, t.next_token())] {
                    let tight = neighbour.is_some_and(|n| !trivia_kind(n.kind()));
                    assert_eq!(
                        adjacent(&t.parent().unwrap(), t.index(), dir),
                        tight,
                        "{t:?} {dir:?}"
                    );
                }
            }
        };
        let lib = Prelude::standard().unwrap();
        for text in ["a+b * (-c+d)", "1..2 + 1..2", "f(x, y)// note\n"] {
            check(&lib.parse(text.into()).unwrap());
        }
        let mut b = rowan::GreenNodeBuilder::new();
        b.start_node(K::Root.into());
        b.token(K::Identifier.into(), "x");
        b.start_node(K::OperatorChain.into());
        b.start_node(K::IdentifierExpression.into());
        b.finish_node();
        b.token(K::Identifier.into(), "y");
        b.finish_node();
        b.token(K::Whitespace.into(), " ");
        b.token(K::Identifier.into(), "z");
        b.finish_node();
        check(&Node::new_root(b.finish()));
    }

    #[test]
    fn separated_addition_has_two_range_operands_before_type_checking() {
        let lib = Prelude::standard().unwrap();
        let root = lib.parse("1..2 + 1..2".into()).unwrap();
        let chain = root.first_child().unwrap();
        let nodes: Vec<_> = chain.children().collect();
        let Group::Binary(Infix::Add, a, b) = parse(lib, &nodes, &chain).unwrap() else {
            panic!("expected addition at the root");
        };
        for range in [a, b] {
            assert!(matches!(*range, Group::Binary(Infix::Inclusive, _, _)));
        }
    }
}
