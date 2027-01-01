//! §3.4. A lambda header interleaves bare name tokens and pattern
//! nodes. Both consume one arrow at their original source position.
use super::*;
use rowan::NodeOrToken;
use std::collections::HashSet;

pub(super) enum Parameter {
    Name(rowan::GreenToken),
    Pattern(Node),
}

// Each stage needs either a spelling or the pattern's exact child index.
// Keep both on the green tree until a consumer needs the pattern cursor.
fn stages(
    green: &rowan::GreenNodeData,
    names: bool,
    start: usize,
) -> impl Iterator<Item = (usize, Option<&rowan::GreenTokenData>)> {
    green
        .children()
        .enumerate()
        .skip(start)
        .filter_map(move |(i, part)| match part {
            NodeOrToken::Token(t) if names && t.kind() == K::Identifier.into() => {
                Some((i, Some(t)))
            }
            NodeOrToken::Node(p) if p.kind() == K::Pattern.into() => Some((i, None)),
            _ => None,
        })
}

pub(super) fn parameters(lambda: &Node) -> impl Iterator<Item = Parameter> + use<> {
    // A for body is also passed to the library as a single-pattern lambda.
    let names = lambda.kind() == K::LambdaExpression;
    let lambda = lambda.clone();
    let mut offset = 0;
    let mut nodes = None;
    std::iter::from_fn(move || {
        // Rowan's green children specialize nth on the underlying slice.
        let green = lambda.green();
        let (i, token) = stages(&green, names, offset).next()?;
        offset = i + 1;
        Some(if let Some(t) = token {
            Parameter::Name(t.to_owned())
        } else {
            let cursor = nodes.get_or_insert_with(|| lambda.children());
            Parameter::Pattern(cursor.find(|n| n.index() == i)?)
        })
    })
}

pub(super) fn validate(lambda: &Node) -> Check<()> {
    validate_from(lambda, 0)
}

pub(super) fn validate_from(lambda: &Node, supplied: usize) -> Check<()> {
    // A nonempty suffix of ordinary name tokens always passes. With
    // distinct names there is no error, and duplicates are shadowing
    // between independent stages. No binder set or token cursor is needed.
    if lambda.kind() == K::LambdaExpression {
        let green = lambda.green();
        let mut rest = stages(&green, true, 0)
            .skip(supplied)
            .map(|(_, t)| t.is_some_and(|t| ordinary_name(t.text())));
        if rest.next() == Some(true) && rest.all(|ordinary| ordinary) {
            return Ok(());
        }
    }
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

fn ordinary_name(name: &str) -> bool {
    !name.starts_with('&') && !matches!(name, "true" | "false")
}

fn ordinary_scalar_stage(param: Parameter) -> bool {
    match param {
        Parameter::Name(token) => ordinary_name(token.text()),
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
                || identifier_text(&head).is_ok_and(|name| !ordinary_name(&name))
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

#[test]
fn parameter_order_and_occurrences_match_the_syntax_cursor() {
    let mut b = rowan::GreenNodeBuilder::new();
    b.start_node(K::LambdaExpression.into());
    b.token(K::Identifier.into(), "a");
    b.token(K::Whitespace.into(), " ");
    for _ in 0..2 {
        b.start_node(K::Pattern.into());
        b.finish_node();
    }
    b.token(K::Identifier.into(), "引数");
    b.start_node(K::OperatorChain.into());
    b.finish_node();
    b.finish_node();
    let root = Node::new_root(b.finish());
    for n in [root.clone(), root.clone_for_update()] {
        let mut actual = parameters(&n);
        assert!(matches!(actual.next(), Some(Parameter::Name(t)) if t.text()=="a"));
        for i in 2..=3 {
            assert!(matches!(actual.next(), Some(Parameter::Pattern(p)) if p.index()==i));
        }
        assert!(matches!(actual.next(), Some(Parameter::Name(t)) if t.text()=="引数"));
        assert!(actual.next().is_none());
        assert!(validate_from(&n, 3).is_ok());
        assert!(validate_from(&n, 4).is_err());
    }
}
