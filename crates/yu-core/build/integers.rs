// Build one closed group of integer primitives, arithmetic and comparisons.
// Saturated operators are checked again against the resolved standard prelude.
use super::scalar::{Operand, parts, primitive, range, words};
use std::collections::BTreeSet;
use std::fmt::Write;
use yu_syntax::{SyntaxKind as K, SyntaxNode as Node};

pub fn compile(root: &Node) -> Option<String> {
    let mut expected = BTreeSet::from([
        "div", "mod", "eq", "lt", "le", "gt", "ge", "add", "sub", "mul",
    ]);
    let mut checked = String::from("&[\n");
    for item in root.children() {
        if item.kind() != K::BindingStatement {
            return None;
        }
        let [header, body] = parts(&item, [K::BindingHeader, K::BindingBody])?;
        let [pattern] = parts(&header, [K::Pattern])?;
        let [expression] = parts(&body, [K::OperatorChain])?;
        let declaration = words(&header);
        let tokens = declaration.iter().map(String::as_str).collect::<Vec<_>>();
        let (name, args, annotated) = match tokens.as_slice() {
            ["pub", "div", x, y, "="] => ("div", [*x, *y], false),
            ["pub", "(", "mod", ")", x, y, "="] => ("mod", [*x, *y], false),
            [
                "pub",
                name,
                "(",
                x,
                ":",
                "int",
                ",",
                y,
                ":",
                "int",
                ")",
                "=",
            ] => (*name, [*x, *y], true),
            _ => return None,
        };
        if !expected.remove(name)
            || args[0] == args[1]
            || args
                .iter()
                .any(|a| matches!(*a, "true" | "false" | "_" | "builtin"))
        {
            return None;
        }
        let (operation, operands) = if annotated {
            let [_, tail] = parts(&pattern, [K::IdentifierPattern, K::PatternCallTail])?;
            for arg in parts(&tail, [K::Pattern, K::Pattern])? {
                let [_, ann] = parts(&arg, [K::IdentifierPattern, K::PatternTypeAnnotation])?;
                parts(&ann, [K::TypeExpression])?;
            }
            infix(&expression, name, args)?
        } else {
            let head = if name == "div" {
                K::IdentifierPattern
            } else {
                K::ParenthesizedPattern
            };
            let tail = K::PatternMlApplicationTail;
            let [_, x, y] = parts(&pattern, [head, tail, tail])?;
            for arg in [x, y] {
                let [param] = parts(&arg, [K::Pattern])?;
                parts(&param, [K::IdentifierPattern])?;
            }
            let op = format!("int_{name}");
            let operands = primitive(&expression, &op, &args)?;
            (format!("Operation::Builtin({op:?})"), operands)
        };
        writeln!(checked, "IntegerFunction {{ name: {name:?}, op: {operation}, body: {:?}, operands: {operands:?} }},", range(&expression)).ok()?;
    }
    checked.push(']');
    expected.is_empty().then_some(checked)
}

fn infix<'a>(body: &Node, name: &str, args: [&'a str; 2]) -> Option<(String, Vec<Operand<'a>>)> {
    let (symbol, op) = match name {
        "add" => ("+", "Add"),
        "sub" => ("-", "Sub"),
        "mul" => ("*", "Mul"),
        "eq" => ("==", "Eq"),
        "lt" | "ge" => ("<", "Less"),
        "gt" | "le" => (">", "Greater"),
        _ => return None,
    };
    let (inner, negate) = if matches!(name, "ge" | "le") {
        let [_, paren] = parts(body, [K::PrefixOperatorUse, K::ParenthesizedExpression])?;
        let [inner] = parts(&paren, [K::OperatorChain])?;
        if words(body) != ["not", "(", args[0], symbol, args[1], ")"] {
            return None;
        }
        let sites = Some((range(&paren), range(&inner)));
        (inner, sites)
    } else {
        (body.clone(), None)
    };
    let [x, _, y] = parts(
        &inner,
        [
            K::IdentifierExpression,
            K::InfixOperatorUse,
            K::IdentifierExpression,
        ],
    )?;
    if words(&inner) != [args[0], symbol, args[1]] {
        return None;
    }
    let operation = format!("Operation::Binary({symbol:?}, Infix::{op}, {negate:?})");
    Some((operation, vec![(args[0], range(&x)), (args[1], range(&y))]))
}
