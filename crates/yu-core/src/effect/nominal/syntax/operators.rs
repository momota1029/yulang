//! Resolve the method used by a binary operator in the imported prelude.
//! Recognize the two lazy Boolean forms by the thunk calls in the body.
use super::{Diagnostic, K, Node, children, identifier, one, tokens, unsupported};
use std::collections::HashMap;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Infix {
    Add,
    Sub,
    Mul,
    Div,
    Eq,
    Less,
    Greater,
    Inclusive,
    HalfOpen,
    Pipe,
    ShortCircuit { stop: bool, close_right: bool },
    Other,
}

const FORWARDS: &[(&str, Infix)] = &[
    ("add", Infix::Add),
    ("sub", Infix::Sub),
    ("mul", Infix::Mul),
    ("div", Infix::Div),
    ("eq", Infix::Eq),
    ("lt", Infix::Less),
    ("gt", Infix::Greater),
];

impl Infix {
    pub(super) fn method(self) -> Option<&'static str> {
        FORWARDS
            .iter()
            .find_map(|&(name, op)| (op == self).then_some(name))
    }
}

// Retain the declaring root for lexical lookup and the operator body for
// both constraint generation and emission. Rowan red nodes are per image.
#[derive(Default)]
pub(super) struct Bodies {
    prefix: HashMap<String, Body>,
    infix: HashMap<String, Body>,
}

struct Body {
    lazy: bool,
    root: rowan::GreenNode,
    index: usize,
}

impl Bodies {
    fn insert(&mut self, prefix: bool, header: &Node, rhs: &Node) -> Result<(), Diagnostic> {
        let name = header.first_child().ok_or_else(|| unsupported(header))?;
        let symbol = tokens(&name)
            .find(|t| t.kind() == K::Operator)
            .ok_or_else(|| unsupported(&name))?;
        let table = if prefix {
            &mut self.prefix
        } else {
            &mut self.infix
        };
        let root = rhs.parent().ok_or_else(|| unsupported(rhs))?;
        let body = Body {
            lazy: tokens(header).any(|t| t.kind() == K::LazyKw),
            root: root.green().into_owned(),
            index: rhs.index(),
        };
        if table.insert(symbol.text().into(), body).is_some() {
            return Err(unsupported(header));
        }
        Ok(())
    }

    pub fn prefix(&self, name: &str) -> bool {
        self.prefix.contains_key(name)
    }
    pub fn infix(&self, name: &str) -> bool {
        self.infix.contains_key(name)
    }

    pub fn body(&self, op: &Node) -> Option<(Node, bool)> {
        let table = if op.kind() == K::PrefixOperatorUse {
            &self.prefix
        } else {
            &self.infix
        };
        let body = table.get(tokens(op).next()?.text())?;
        let rhs = Node::new_root(body.root.clone())
            .children_with_tokens()
            .nth(body.index)?
            .into_node()?;
        Some((rhs, body.lazy))
    }
}

pub(super) fn load(
    table: &mut HashMap<String, Infix>,
    prefixes: &mut Vec<(String, Node, Node)>,
    not: &mut std::collections::HashSet<String>,
    projections: &mut HashMap<String, String>,
    bodies: &mut Bodies,
    header: &Node,
    rhs: &Node,
) -> Result<(), Diagnostic> {
    let mut kinds = tokens(header)
        .filter(|t| !(t.kind() == K::Identifier && t.text() == "like"))
        .map(|t| t.kind());
    // The syntax environment has already checked and resolved the powers.
    // Only the first name binds the operator, even with a 'like' reference.
    let infix_name = || {
        header
            .first_child()
            .filter(|n| n.kind() == K::OperatorName)
            .ok_or_else(|| unsupported(header))
    };
    if kinds.next() != Some(K::PubKw) {
        return Err(unsupported(header));
    }
    let special = |expected: &str, receiver: &str, method: &str| -> Result<(), Diagnostic> {
        let op = header.first_child().ok_or_else(|| unsupported(header))?;
        let symbol = tokens(&op)
            .find(|t| t.kind() == K::Operator)
            .ok_or_else(|| unsupported(&op))?;
        let mut fields = rhs.children();
        let Some(head) = fields.next() else {
            return Err(unsupported(rhs));
        };
        let Some(tail) = fields.next() else {
            return Err(unsupported(rhs));
        };
        if symbol.text() != expected
            || head.kind() != K::IdentifierExpression
            || identifier(&head)? != receiver
            || tail.kind() != K::PathTail
            || identifier(&tail)? != method
        {
            return Err(unsupported(rhs));
        }
        if matches!(expected, "last" | "next" | "redo")
            && !fields
                .next()
                .is_some_and(|t| t.kind() == K::CallTail && t.children().next().is_none())
        {
            return Err(unsupported(rhs));
        }
        if fields.next().is_some() {
            return Err(unsupported(rhs));
        }
        Ok(())
    };
    match (kinds.next(), kinds.next(), kinds.next()) {
        (Some(K::NullfixKw), Some(K::Equals), None) => {
            let op = one(header, K::OperatorName)?;
            let name = tokens(&op)
                .find(|t| t.kind() == K::Operator)
                .ok_or_else(|| unsupported(&op))?;
            if !matches!(name.text(), "last" | "next" | "redo") {
                return Err(unsupported(&op));
            }
            special(name.text(), "loop", name.text())?
        }
        (Some(K::SuffixKw), Some(K::Equals), None) => special("..", "range", "from_included")
            .or_else(|_| special("<..", "range", "from_excluded"))?,
        (Some(K::PrefixKw), Some(K::Equals), None) => {
            // A unary projection like the prelude's \e -> e.throw
            // invokes exactly the method named by the imported body.
            if let Ok(lambda) = one(rhs, K::LambdaExpression) {
                let chain = one(&lambda, K::OperatorChain)?;
                let [arg, field] = children(&chain, [K::IdentifierExpression, K::FieldTail])?;
                if identifier(&arg)? != identifier(&lambda)? {
                    return Err(unsupported(&lambda));
                }
                let [op, _] = children(header, [K::OperatorName, K::BindingPower])?;
                let symbol = tokens(&op)
                    .find(|t| t.kind() == K::Operator)
                    .ok_or_else(|| unsupported(&op))?;
                projections.insert(symbol.text().to_owned(), identifier(&field)?);
                return Ok(());
            }
            if let Ok([owner, module, name]) =
                children(rhs, [K::IdentifierExpression, K::PathTail, K::PathTail])
                && identifier(&owner)? == "std"
                && identifier(&module)? == "bool"
                && identifier(&name)? == "not"
            {
                let [name, _] = children(header, [K::OperatorName, K::BindingPower])?;
                let symbol = tokens(&name)
                    .find(|t| t.kind() == K::Operator)
                    .ok_or_else(|| unsupported(header))?;
                not.insert(symbol.text().into());
                return Ok(());
            }
            let [owner, name] = children(rhs, [K::IdentifierExpression, K::PathTail])?;
            if identifier(&owner)? != "builtin" {
                let [op, _] = children(header, [K::OperatorName, K::BindingPower])?;
                let symbol = tokens(&op)
                    .find(|t| t.kind() == K::Operator)
                    .ok_or_else(|| unsupported(&op))?;
                prefixes.push((symbol.text().to_owned(), owner, name));
            } else if identifier(&name)? != "negate" {
                return Err(unsupported(rhs));
            }
        }
        (Some(K::LazyKw), Some(K::PrefixKw), Some(K::Equals)) if kinds.next().is_none() => {
            bodies.insert(true, header, rhs)?;
        }
        (Some(K::LazyKw), Some(K::InfixKw), Some(K::Equals)) if kinds.next().is_none() => {
            let name = infix_name()?;
            let symbol = tokens(&name)
                .find(|t| t.kind() == K::Operator)
                .ok_or_else(|| unsupported(&name))?;
            let Ok(op) = short_circuit(rhs) else {
                return bodies.insert(false, header, rhs);
            };
            if table.insert(symbol.text().into(), op).is_some() {
                return Err(unsupported(header));
            }
        }
        (Some(K::InfixKw), Some(K::Equals), None) => {
            let name = infix_name()?;
            let symbol = tokens(&name)
                .find(|t| t.kind() == K::Operator)
                .ok_or_else(|| unsupported(&name))?;
            let range = if special("..", "range", "inclusive").is_ok() {
                Some(Infix::Inclusive)
            } else if special("..<", "range", "range").is_ok() {
                Some(Infix::HalfOpen)
            } else {
                None
            };
            if let Some(op) = range {
                if table.insert(symbol.text().into(), op).is_some() {
                    return Err(unsupported(header));
                }
                return Ok(());
            }
            let (x, inner) = parameter(rhs)?;
            let (y, body) = parameter(&inner)?;
            if let Ok([f, arg]) = children(&body, [K::IdentifierExpression, K::MlArgument]) {
                let arg = one(&one(&arg, K::OperatorChain)?, K::IdentifierExpression)?;
                if x == y
                    || identifier(&f)? != y
                    || identifier(&arg)? != x
                    || table.insert(symbol.text().into(), Infix::Pipe).is_some()
                {
                    return Err(unsupported(&body));
                }
                return Ok(());
            }
            // Standard comparisons compose existing operators. Retain
            // the original binders and call their body on values.
            let comparison = if let Ok([prefix, group]) =
                children(&body, [K::PrefixOperatorUse, K::ParenthesizedExpression])
                && tokens(&prefix)
                    .next()
                    .is_some_and(|t| not.contains(t.text()))
                && tokens(&group).map(|t| t.kind()).eq([K::LParen, K::RParen])
            {
                one(&group, K::OperatorChain)?
            } else {
                body.clone()
            };
            if x != y
                && comparison
                    .children()
                    .any(|n| n.kind() == K::InfixOperatorUse)
                && comparison.children().all(|n| match n.kind() {
                    K::IdentifierExpression => identifier(&n).is_ok_and(|v| v == x || v == y),
                    K::InfixOperatorUse => tokens(&n)
                        .next()
                        .is_some_and(|t| table.contains_key(t.text())),
                    _ => false,
                })
            {
                return bodies.insert(false, header, rhs);
            }
            let [recv, field, arg] = children(
                &body,
                [K::IdentifierExpression, K::FieldTail, K::MlArgument],
            )?;
            let arg = one(&one(&arg, K::OperatorChain)?, K::IdentifierExpression)?;
            if x == y || identifier(&recv)? != x || identifier(&arg)? != y {
                return Err(unsupported(&body));
            }
            let field = identifier(&field)?;
            let op = FORWARDS
                .iter()
                .find_map(|&(name, op)| (field == name).then_some(op))
                .unwrap_or(Infix::Other);
            if table.insert(symbol.text().into(), op).is_some() {
                return Err(unsupported(header));
            }
        }
        _ => return Err(unsupported(header)),
    }
    Ok(())
}

fn parameter(rhs: &Node) -> Result<(String, Node), Diagnostic> {
    let lambda = one(rhs, K::LambdaExpression)?;
    if !tokens(&lambda)
        .map(|t| t.kind())
        .eq([K::Backslash, K::Identifier, K::Arrow])
    {
        return Err(unsupported(&lambda));
    }
    let name = identifier(&lambda)?;
    if matches!(name.as_str(), "_" | "true" | "false") {
        return Err(unsupported(&lambda));
    }
    Ok((name, one(&lambda, K::OperatorChain)?))
}

// Record whether the body forces the second thunk in its own condition
// or simply returns it. Resolve the operator by its definition.
fn short_circuit(rhs: &Node) -> Result<Infix, Diagnostic> {
    let (a, inner) = parameter(rhs)?;
    let (b, body) = parameter(&inner)?;
    if a == b {
        return Err(unsupported(rhs));
    }
    let branch = |expr: &Node, name: &str| {
        let case = one(&super::expressions::strip(expr)?, K::IfExpression)?;
        let [yes, no] = children(&case, [K::IfArm, K::ElseArm])?;
        let [cond, left] = children(&yes, [K::Condition, K::OperatorChain])?;
        let [head, tail] = children(
            &one(&cond, K::OperatorChain)?,
            [K::IdentifierExpression, K::CallTail],
        )?;
        if identifier(&head)? != name
            || tail.children().next().is_some()
            || !tokens(&tail).map(|t| t.kind()).eq([K::LParen, K::RParen])
        {
            return Err(unsupported(&cond));
        }
        Ok((left, one(&no, K::OperatorChain)?))
    };
    let bit = |n: &Node, expected: &str| {
        one(n, K::IdentifierExpression)
            .and_then(|x| identifier(&x))
            .is_ok_and(|x| x == expected)
    };
    let (yes, no) = branch(&body, &a)?;
    let (stop, next) = if bit(&yes, "true") {
        (true, no)
    } else if bit(&no, "false") {
        (false, yes)
    } else {
        return Err(unsupported(&body));
    };
    if let Ok([head, tail]) = children(&next, [K::IdentifierExpression, K::CallTail])
        && identifier(&head)? == b
        && tail.children().next().is_none()
        && tokens(&tail).map(|t| t.kind()).eq([K::LParen, K::RParen])
    {
        return Ok(Infix::ShortCircuit {
            stop,
            close_right: false,
        });
    }
    let (yes, no) = branch(&next, &b)?;
    if !bit(&yes, "true") || !bit(&no, "false") {
        return Err(unsupported(&next));
    }
    Ok(Infix::ShortCircuit {
        stop,
        close_right: true,
    })
}
