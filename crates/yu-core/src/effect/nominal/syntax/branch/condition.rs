//! The CST keeps an operator chain flat. Group the Boolean conditions
//! of both ordinary expressions and handler arms using imported fixities.
use super::super::{SyntaxToken, operators::Infix, tokens, trivia};
use super::{Diagnostic, K, Node, Prelude, unsupported};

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
    Lazy(Op, Box<Self>, Option<Box<Self>>),
    Projection(Op, Box<Self>),
    Binary(Infix, Box<Self>, Box<Self>),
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
            Self::Lazy(p, a, b) => Tree::Lazy(op(p), child(a), b.as_deref().map(child)),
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
            Self::Lazy(_, a, Some(_)) => a.first_node(),
            Self::Negate(node, _) | Self::Lazy(node, _, None) | Self::Projection(node, _) => {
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

fn adjacent(token: Option<SyntaxToken>) -> bool {
    token.is_some_and(|t| !trivia(&t))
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
    let mut rest = ns;
    let g = group(lib, &mut rest, None, site)?;
    if let Some(n) = rest.first() {
        return Err(unsupported(n));
    }
    Ok(g)
}

fn group<'a>(
    lib: &Prelude,
    rest: &mut &'a [Node],
    min: Option<Power<'_>>,
    site: &Node,
) -> Result<Group<'a>, Diagnostic> {
    let Some((head, tail)) = rest.split_first() else {
        return Err(unsupported(site));
    };
    let mut lhs = if head.kind() == K::PrefixOperatorUse
        && tokens(head).next().is_some_and(|t| {
            lib.not.contains(t.text())
                || lib.lazy.prefix(t.text())
                || lib.projections.contains_key(t.text())
                || lib.is_negation(t.text())
        }) {
        let t = tokens(head).next().ok_or_else(|| unsupported(head))?;
        let table = lib.syntax.operators();
        let op = table
            .definition(t.text())
            .ok_or_else(|| unsupported(head))?;
        let right = op
            .prefix_right_binding_power()
            .ok_or_else(|| unsupported(head))?;
        *rest = tail;
        let right = Power {
            tight: adjacent(t.next_token()),
            declared: right,
        };
        let argument = Box::new(group(lib, rest, Some(right), head)?);
        if lib.lazy.prefix(t.text()) {
            Group::Lazy(head, argument, None)
        } else if lib.projections.contains_key(t.text()) {
            Group::Projection(head, argument)
        } else if lib.not.contains(t.text()) {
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
        let token = tokens(site).next().ok_or_else(|| unsupported(site))?;
        let table = lib.syntax.operators();
        let def = table
            .definition(token.text())
            .ok_or_else(|| unsupported(site))?;
        let (left, right) = def
            .infix_binding_powers()
            .ok_or_else(|| unsupported(site))?;
        let tight = adjacent(token.prev_token()) && adjacent(token.next_token());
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
        let rhs = group(lib, rest, Some(right), site)?;
        lhs = if lib.lazy.infix(token.text()) {
            Group::Lazy(site, Box::new(lhs), Some(Box::new(rhs)))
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
