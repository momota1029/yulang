//! §3.4. A lambda header interleaves bare name tokens and pattern
//! nodes. Both consume one arrow at their original source position.
use super::*;
use rowan::NodeOrToken;
use std::collections::HashSet;
use yu_syntax::SyntaxToken;

pub(super) enum Parameter {
    Name(SyntaxToken),
    Pattern(Node),
}

pub(super) fn parameters(lambda: &Node) -> impl Iterator<Item = Parameter> + use<> {
    // A for body is also passed to the library as a single-pattern lambda.
    let names = lambda.kind() == K::LambdaExpression;
    lambda
        .children_with_tokens()
        .filter_map(move |part| match part {
            NodeOrToken::Token(t) if names && t.kind() == K::Identifier => Some(Parameter::Name(t)),
            NodeOrToken::Node(p) if p.kind() == K::Pattern => Some(Parameter::Pattern(p)),
            _ => None,
        })
}

pub(super) fn validate(lambda: &Node) -> Check<()> {
    let mut bound = HashSet::new();
    let mut params = parameters(lambda).peekable();
    if params.peek().is_none() {
        return Err(unsupported(lambda));
    }
    for param in params {
        match param {
            Parameter::Name(t) => {
                if t.text() != "_" && !bound.insert(t.text().to_owned()) {
                    return Err(error(lambda, Cause::Duplicate(t.text().to_owned())));
                }
            }
            Parameter::Pattern(pat) => super::super::binders::extend(&pat, &mut bound)?,
        }
    }
    Ok(())
}
