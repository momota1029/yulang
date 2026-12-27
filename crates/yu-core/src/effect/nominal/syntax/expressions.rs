use super::{
    Cause, Diagnostic, K, Node, Prelude, children, declarations::Scope, error, has_tokens,
    identifier, one, tokens, unsupported,
};
use crate::effect::{
    Instr, Value,
    call::{Factory, Permission},
    nominal::{Body, Subject},
};
use num_bigint::BigInt;

impl Scope {
    pub(super) fn subject(&self, node: &Node) -> Result<(usize, Subject), Diagnostic> {
        let chain = strip(node)?;
        let mut parts = chain.children().peekable();
        let head = parts.next().ok_or_else(|| unsupported(&chain))?;
        if head.kind() == K::IfExpression && parts.peek().is_none() {
            let [yes, no] = children(&head, [K::IfArm, K::ElseArm])?;
            let [cond, left] = children(&yes, [K::Condition, K::OperatorChain])?;
            let right = one(&no, K::OperatorChain)?;
            let test = scalar(&one(&cond, K::OperatorChain)?, None)?;
            let (owner, a) = self.subject(&left)?;
            let (other, b) = self.subject(&right)?;
            if owner != other {
                return Err(error(&right, Cause::WrongEnum));
            }
            return Ok((owner, Subject::Branch(test, Box::new(a), Box::new(b))));
        }
        if head.kind() != K::IdentifierExpression {
            return Err(unsupported(&head));
        }
        let path = parts.next_if(|p| p.kind() == K::PathTail);
        let key = self
            .resolve(&head, path.as_ref())?
            .ok_or_else(|| error(&head, Cause::Unknown(head.text().to_string().trim().into())))?;
        let arg = parts.next();
        if parts.next().is_some() || self.unary(key) != arg.is_some() {
            return Err(error(&chain, Cause::Arity));
        }
        let Some(arg) = arg else {
            return Ok((key.owner, Subject::Null(key)));
        };
        let operand = strip(&argument(&arg)?)?;
        let value = if operand
            .children()
            .next()
            .is_some_and(|x| x.kind() == K::LambdaExpression)
        {
            let lambda = one(&operand, K::LambdaExpression)?;
            let normal = self.lambda(&lambda)?;
            // A closed unary lambda is the pure normal-return path of
            // an escaping factory. Its capture is never read.
            Subject::Fn(
                key,
                Box::new(Factory {
                    action: Instr::Lit(Value::Int(0)),
                    permit: Permission::Hidden,
                    rules: vec![],
                    normal,
                }),
            )
        } else {
            Subject::Data(key, scalar(&operand, None)?)
        };
        Ok((key.owner, value))
    }

    pub(super) fn lambda(&self, lambda: &Node) -> Result<Instr, Diagnostic> {
        if !tokens(lambda)
            .map(|t| t.kind())
            .eq([K::Backslash, K::Identifier, K::Arrow])
        {
            return Err(unsupported(lambda));
        }
        let name = identifier(lambda)?;
        if matches!(name.as_str(), "true" | "false") || self.resolve(lambda, None)?.is_some() {
            return Err(unsupported(lambda));
        }
        let body = one(lambda, K::OperatorChain)?;
        scalar(&body, Some(&name))
    }
}

pub(super) fn body(node: &Node, local: Option<&str>) -> Result<Body, Diagnostic> {
    let chain = strip(node)?;
    let mut parts = chain.children();
    if let (Some(name), Some(head), Some(arg)) = (local, parts.next(), parts.next())
        && parts.next().is_none()
        && head.kind() == K::IdentifierExpression
        && identifier(&head)? == name
    {
        return Ok(Body::Call(scalar(&argument(&arg)?, None)?));
    }
    let x = scalar(&chain, local)?;
    Ok(if matches!(x, Instr::Read(_)) {
        Body::Read(x)
    } else {
        Body::Ignore(x)
    })
}

pub(super) fn argument(node: &Node) -> Result<Node, Diagnostic> {
    if !matches!(node.kind(), K::MlArgument | K::CallTail) {
        return Err(unsupported(node));
    }
    one(node, K::OperatorChain)
}

pub(super) fn strip(node: &Node) -> Result<Node, Diagnostic> {
    let mut chain = node.clone();
    loop {
        let green = chain.green();
        let mut iter = green.children().filter_map(|c| c.into_node());
        let Some(first) = iter.next() else {
            return Err(unsupported(&chain));
        };
        if first.kind() != K::ParenthesizedExpression.into() || iter.next().is_some() {
            return Ok(chain);
        }
        let first = chain.first_child().expect("one parenthesized expression");
        if !has_tokens(&first, [K::LParen, K::RParen]) {
            return Err(unsupported(&first));
        }
        chain = one(&first, K::OperatorChain)?;
    }
}

pub(super) fn constant(node: &Node) -> Result<Value, Diagnostic> {
    match scalar(node, None)? {
        Instr::Lit(v) => Ok(v),
        _ => Err(unsupported(node)),
    }
}

pub(super) fn scalar(node: &Node, local: Option<&str>) -> Result<Instr, Diagnostic> {
    let chain = strip(node)?;
    let mut parts = chain.children();
    let head = parts.next().ok_or_else(|| unsupported(&chain))?;
    if parts.next().is_some() {
        return Err(unsupported(&chain));
    }
    match head.kind() {
        K::IntegerLiteral => {
            let literal = tokens(&head).next().ok_or_else(|| unsupported(&head))?;
            let i = literal
                .text()
                .parse()
                .map_err(|_| error(&head, Cause::IntegerRange))?;
            Ok(Instr::Lit(Value::Int(i)))
        }
        K::IdentifierExpression => {
            let name = identifier(&head)?;
            match name.as_str() {
                "true" => Ok(Instr::Lit(Value::Bit(true))),
                "false" => Ok(Instr::Lit(Value::Bit(false))),
                x if Some(x) == local && x != "_" => Ok(Instr::Read(0)),
                _ => Err(error(&head, Cause::Unknown(name))),
            }
        }
        _ => Err(unsupported(&head)),
    }
}

impl Prelude {
    pub(super) fn integer(&self, pos: &Node) -> Result<BigInt, Diagnostic> {
        let (negate, literal) =
            if let Ok([op, literal]) = children(pos, [K::PrefixOperatorUse, K::IntegerLiteral]) {
                if !tokens(&op)
                    .next()
                    .is_some_and(|t| self.is_negation(t.text()))
                {
                    return Err(unsupported(&op));
                }
                (true, literal)
            } else {
                (false, one(pos, K::IntegerLiteral)?)
            };
        let n = number(&literal)?;
        Ok(if negate { -n } else { n })
    }
}

pub(super) fn number(node: &Node) -> Result<BigInt, Diagnostic> {
    if node.kind() != K::IntegerLiteral {
        return Err(unsupported(node));
    }
    let green = node.green();
    let (kind, text) = super::spellings(&green)
        .next()
        .ok_or_else(|| unsupported(node))?;
    if kind == K::YmHeadingMarker {
        return Ok(text.len().into());
    }
    integer_digits(text, node)
}

pub(super) fn integer_digits(digits: &str, node: &Node) -> Result<BigInt, Diagnostic> {
    let (digits, radix) = match digits.as_bytes() {
        [b'0', b'x', ..] => (&digits[2..], 16),
        [b'0', b'o', ..] => (&digits[2..], 8),
        [b'0', b'b', ..] => (&digits[2..], 2),
        _ => (digits, 10),
    };
    // Avoid the temporary digit buffers for plain machine-size literals.
    // BigInt still handles separators, overflow and invalid spellings.
    if let Ok(value) = u64::from_str_radix(digits, radix) {
        return Ok(value.into());
    }
    BigInt::parse_bytes(digits.as_bytes(), radix).ok_or_else(|| error(node, Cause::IntegerRange))
}

#[test]
fn integer_literals_match_arbitrary_precision_across_the_word_boundary() {
    let site = Node::new_root(rowan::GreenNode::new(
        K::IntegerLiteral.into(),
        std::iter::empty(),
    ));
    for (prefix, radix) in [("", 10), ("0x", 16), ("0o", 8), ("0b", 2)] {
        for n in [0, 1, u64::MAX as u128, 1 << 64, u128::MAX] {
            let value = BigInt::from(n);
            let digits = value.to_str_radix(radix);
            let literal = format!("{prefix}{digits}");
            assert_eq!(integer_digits(&literal, &site).unwrap(), value);
        }
        for digits in ["", "1_0", "1_1_", "g", "1Z", "000", "ff", "FF"] {
            assert_eq!(
                integer_digits(&format!("{prefix}{digits}"), &site).ok(),
                BigInt::parse_bytes(digits.as_bytes(), radix)
            );
        }
    }
}
