// Check the complete companion in the standard operator environment. Only
// direct, fully applied calls with the receiver first are supported.
use std::collections::BTreeMap;
use std::fmt::Write;
use yu_syntax::{SyntaxKind as K, SyntaxNode as Node};

macro_rules! float_methods {
    ($($variant:ident => $name:literal, $arity:literal;)*) => {
        const SIGNATURES: &[(&str, usize)] = &[$(($name, $arity),)*];
    };
}

include!("../src/recursive/branch/vm/primitive/float/signature.rs");

pub fn compile(root: &Node) -> Option<String> {
    let [declaration] = parts(root, [K::TypeDeclaration])?;
    if !words(&declaration)
        .iter()
        .take(5)
        .map(String::as_str)
        .eq(["pub", "type", "float", "with", ":"])
    {
        return None;
    }
    let [companion] = parts(&declaration, [K::DeclarationCompanion])?;
    let [block] = parts(&companion, [K::DeclarationCompanionIndentedBody])?;
    let mut signatures: BTreeMap<_, _> = SIGNATURES.iter().copied().collect();
    let mut checked = String::from("&[\n");
    for statement in block
        .children()
        .filter(|n| n.kind() != K::BlockStatementSeparator)
    {
        if statement.kind() != K::Statement {
            return None;
        }
        let [binding] = parts(&statement, [K::BindingStatement])?;
        let [header, body] = parts(&binding, [K::BindingHeader, K::BindingBody])?;
        let declaration = words(&header);
        let tokens = declaration.iter().map(String::as_str).collect::<Vec<_>>();
        let (name, receiver, extra) = match tokens.as_slice() {
            ["pub", x, ".", name, "="] => (*name, *x, None),
            ["pub", x, ".", name, "(", y, ":", "float", ")", "="] if x != y => {
                (*name, *x, Some(*y))
            }
            _ => return None,
        };
        let [pattern] = parts(&header, [K::Pattern])?;
        if extra.is_some() {
            let [_, _, arg] = parts(
                &pattern,
                [
                    K::IdentifierPattern,
                    K::PatternFieldTail,
                    K::PatternMlApplicationTail,
                ],
            )?;
            let [arg] = parts(&arg, [K::Pattern])?;
            let [paren] = parts(&arg, [K::ParenthesizedPattern])?;
            let [arg] = parts(&paren, [K::Pattern])?;
            let [_, annotation] = parts(&arg, [K::IdentifierPattern, K::PatternTypeAnnotation])?;
            parts(&annotation, [K::TypeExpression])?;
        } else {
            parts(&pattern, [K::IdentifierPattern, K::PatternFieldTail])?;
        }
        let args: Vec<_> = std::iter::once(receiver).chain(extra).collect();
        if args
            .iter()
            .any(|arg| matches!(*arg, "true" | "false" | "_" | "builtin"))
            || signatures.remove(name)? != args.len()
        {
            return None;
        }
        let call = words(&body);
        let [builtin, path, method, supplied @ ..] = call.as_slice() else {
            return None;
        };
        if builtin != "builtin"
            || path != "::"
            || method.strip_prefix("float_")? != name
            || supplied != args.as_slice()
        {
            return None;
        }
        let [expression] = parts(&body, [K::OperatorChain])?;
        let mut chain = expression.children();
        if chain.next()?.kind() != K::IdentifierExpression || chain.next()?.kind() != K::PathTail {
            return None;
        }
        let mut operands = Vec::new();
        for arg in args {
            let actual = chain.next()?;
            if actual.kind() != K::MlArgument {
                return None;
            }
            let [value] = parts(&actual, [K::OperatorChain])?;
            let [id] = parts(&value, [K::IdentifierExpression])?;
            if value.text_range() != id.text_range() || id.text() != arg {
                return None;
            }
            operands.push((arg, range(&id)));
        }
        if chain.next().is_some() {
            return None;
        }
        writeln!(checked, "FloatMethod {{ name: {name:?}, primitive: {method:?}, body: {:?}, operands: &{operands:?} }},", range(&expression)).ok()?;
    }
    checked.push(']');
    signatures.is_empty().then_some(checked)
}

fn parts<const N: usize>(node: &Node, kinds: [K; N]) -> Option<[Node; N]> {
    let items: Vec<_> = node.children().collect();
    if !items.iter().map(Node::kind).eq(kinds) {
        return None;
    }
    items.try_into().ok()
}

fn words(node: &Node) -> Vec<String> {
    node.descendants_with_tokens()
        .filter_map(|t| t.into_token())
        .filter(|t| {
            !matches!(
                t.kind(),
                K::Whitespace | K::LineComment | K::BlockComment | K::Newline
            )
        })
        .map(|t| t.text().to_owned())
        .collect()
}

fn range(node: &Node) -> (u32, u32) {
    (
        node.text_range().start().into(),
        node.text_range().len().into(),
    )
}
