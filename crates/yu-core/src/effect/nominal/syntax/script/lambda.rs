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
    validate_from(lambda, 0)
}

pub(super) fn validate_from(lambda: &Node, supplied: usize) -> Check<()> {
    match distinct_parameters(lambda, supplied) {
        Err(issue)
            if matches!(issue.cause, Cause::Duplicate(_))
                && lambda.kind() == K::LambdaExpression
                && parameters(lambda).skip(supplied).all(ordinary_scalar_stage) =>
        {
            // §3.4. These independent stages are nested lambdas:
            // a later scalar binder may shadow an earlier one.
            Ok(())
        }
        result => result,
    }
}

fn ordinary_scalar_stage(param: Parameter) -> bool {
    match param {
        Parameter::Name(token) => {
            !token.text().starts_with('&') && !matches!(token.text(), "true" | "false")
        }
        Parameter::Pattern(pat) => {
            let Some(pat) = bindings::parameter_pattern(pat) else {
                return false;
            };
            let mut parts = pat.children();
            let Some(head) = parts.next() else {
                return false;
            };
            if head.kind() != K::IdentifierPattern
                || !tokens(&head).map(|t| t.kind()).eq([K::Identifier])
                || identifier(&head).is_ok_and(|name| {
                    name.starts_with('&') || matches!(name.as_str(), "true" | "false")
                })
            {
                return false;
            }
            match parts.next() {
                None => true,
                Some(ann) if ann.kind() == K::PatternTypeAnnotation && parts.next().is_none() => {
                    one(&ann, K::TypeExpression).is_ok_and(|ty| {
                        ty.first_child().is_none()
                            && tokens(&ty).map(|t| t.kind()).eq([K::Identifier])
                            && identifier(&ty).is_ok_and(|name| Base::from_name(&name).is_some())
                    })
                }
                _ => false,
            }
        }
    }
}

fn distinct_parameters(lambda: &Node, supplied: usize) -> Check<()> {
    let mut bound = HashSet::new();
    let mut params = parameters(lambda).skip(supplied).peekable();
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
