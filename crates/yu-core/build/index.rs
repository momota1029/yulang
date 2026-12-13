//! Lower the scalar Index implementation. Names are resolved here, not
//! pasted into Rust. A pattern payload can only be returned in its own
//! arm. The other possible result is an abort of type never.
use std::sync::Arc;
use yu_syntax::{SyntaxKind as K, SyntaxNode as Node, parse_file, scan_header};

type Check<T> = Result<T, String>;

enum Action {
    Payload,
    Abort(String),
}

impl Action {
    fn render(&self) -> &str {
        match self {
            Self::Payload => "Exit::Return(item)",
            Self::Abort(code) => code,
        }
    }
}

pub fn compile(prelude: &str, source: &str) -> Check<String> {
    let tags = optional_layout(&parse(prelude)?)?;
    let root = parse(source)?;
    let [role, implementation] = parts(&root, [K::RoleDeclaration, K::ImplDeclaration])?;
    let sig = words(&role);
    let s = names(&sig);
    let [
        "pub",
        "role",
        "Index",
        owner,
        key,
        ":",
        "type",
        "value",
        "our",
        receiver,
        ".",
        "index",
        ":",
        arg,
        "->",
        "value",
    ] = s.as_slice()
    else {
        return Err(bad(&role));
    };
    if owner.strip_prefix('\'') != Some(*receiver)
        || arg != key
        || key == owner
        || !key.starts_with('\'')
    {
        return Err(bad(&role));
    }
    let [head, block] = parts(
        &implementation,
        [K::TypeExpression, K::IndentedStatementBlock],
    )?;
    let args = words(&head);
    let ["Index", "(", "list", elem, ")", "int"] = names(&args)[..] else {
        return Err(bad(&head));
    };
    let [associated, method] = parts(&block, [K::Statement, K::Statement])?;
    if !elem.starts_with('\'') || words(&associated) != ["type", "value", "=", elem] {
        return Err(bad(&associated));
    }
    let binding = only(&method, K::BindingStatement)?;
    let [header, body] = parts(&binding, [K::BindingHeader, K::BindingBody])?;
    let params = words(&header);
    let ["our", xs, ".", "index", i, "="] = names(&params)[..] else {
        return Err(bad(&header));
    };
    if xs == i
        || [xs, i]
            .iter()
            .any(|s| matches!(*s, "_" | "true" | "false" | "builtin"))
    {
        return Err(bad(&header));
    }
    let case = only(&only(&body, K::OperatorChain)?, K::CaseExpression)?;
    let [subject, arms] = parts(&case, [K::CaseScrutinee, K::CaseBlock])?;
    if words(&subject) != ["builtin", "::", "list_get", xs, i] {
        return Err(bad(&subject));
    }

    let mut choices = [None, None];
    for arm in arms.children().filter(|n| n.kind() != K::CaseArmSeparator) {
        if arm.kind() != K::CaseArm {
            return Err(bad(&arm));
        }
        let [pattern, rhs] = parts(&arm, [K::Pattern, K::OperatorChain])?;
        let pat = words(&pattern);
        let (slot, binder) = match names(&pat).as_slice() {
            ["opt", "::", tag] if *tag == tags[0] => (0, None),
            ["opt", "::", tag, x]
                if *tag == tags[1]
                    && *x != xs
                    && *x != i
                    && !matches!(*x, "true" | "false" | "builtin") =>
            {
                (1, Some(*x))
            }
            _ => return Err(bad(&pattern)),
        };
        let result = if binder.is_some_and(|x| x != "_" && words(&rhs) == [x]) {
            Action::Payload
        } else {
            Action::Abort(abort(&rhs, xs, i)?)
        };
        if choices[slot].replace(result).is_some() {
            return Err(format!("duplicate arm at {:?}", pattern.text_range()));
        }
    }
    let [Some(missing), Some(found)] = choices else {
        return Err("non-exhaustive opt case".into());
    };
    let payload = if matches!(found, Action::Payload) {
        "item"
    } else {
        "_"
    };
    let (found, missing) = (found.render(), missing.render());
    Ok(format!(
        "match list_get(xs, position) {{ Some({payload}) => {found}, None => {missing} }}"
    ))
}

fn abort(expr: &Node, xs: &str, i: &str) -> Check<String> {
    let [module, method, arg] = parts(expr, [K::IdentifierExpression, K::PathTail, K::MlArgument])?;
    if words(&module) != ["builtin"] || words(&method) != ["::", "abort"] {
        return Err(bad(expr));
    }
    let literal = only(&only(&arg, K::OperatorChain)?, K::StringLiteral)?;
    let mut template = String::new();
    let mut args = String::new();
    for part in literal.children_with_tokens() {
        match part.kind() {
            K::StringStart | K::StringEnd if part.to_string() == "\"" => {}
            K::StringText => {
                template.push_str(&part.to_string().replace('{', "{{").replace('}', "}}"));
            }
            K::StringInterpolation => {
                let field = only(&part.into_node().unwrap(), K::StringInterpolationBody)?;
                let value = words(&only(&field, K::Statement)?);
                if value == [i] {
                    args.push_str(", position");
                } else if value == ["builtin", "::", "length", xs] {
                    args.push_str(", xs.len()");
                } else {
                    return Err(bad(&field));
                }
                template.push_str("{}");
            }
            _ => return Err(bad(&literal)),
        }
    }
    Ok(format!("Exit::Abort(format!({template:?}{args}).into())"))
}

/// The list_get ABI returns the prelude's binary option, with one
/// payload and one empty constructor. The tag spelling is not fixed.
fn optional_layout(root: &Node) -> Check<[String; 2]> {
    let decl = root
        .children()
        .find(|n| n.kind() == K::EnumDeclaration && words(n).get(2).is_some_and(|x| x == "opt"))
        .ok_or("missing opt")?;
    let fields = words(&decl);
    let (empty, full) = match names(&fields).as_slice() {
        ["pub", "enum", "opt", t, "=", a, "|", b, u] if t == u => (*a, *b),
        ["pub", "enum", "opt", t, "=", a, u, "|", b] if t == u => (*b, *a),
        _ => return Err(bad(&decl)),
    };
    if empty == full {
        return Err(bad(&decl));
    }
    Ok([empty.into(), full.into()])
}

fn parse(src: &str) -> Check<Node> {
    let text: Arc<str> = src.into();
    let parsed = parse_file(text.clone(), Arc::new(scan_header(text)), Arc::default());
    if !parsed.structural_recoveries().is_empty()
        || !parsed
            .syntax_diagnostics()
            .map_err(|_| "syntax diagnostics")?
            .is_empty()
    {
        return Err("invalid library syntax".into());
    }
    Ok(Node::new_root(parsed.green().clone()))
}

fn parts<const N: usize>(node: &Node, expected: [K; N]) -> Check<[Node; N]> {
    let parts: Vec<_> = node
        .children()
        .filter(|n| n.kind() != K::BlockStatementSeparator)
        .collect();
    if !parts.iter().map(Node::kind).eq(expected) {
        return Err(bad(node));
    }
    parts.try_into().map_err(|_| bad(node))
}

fn only(node: &Node, kind: K) -> Check<Node> {
    let [child] = parts(node, [kind])?;
    Ok(child)
}

fn words(node: &Node) -> Vec<String> {
    node.descendants_with_tokens()
        .filter_map(|x| x.into_token())
        .filter(|t| {
            !matches!(
                t.kind(),
                K::Whitespace | K::Newline | K::LineComment | K::BlockComment
            )
        })
        .map(|t| t.text().to_owned())
        .collect()
}

fn names(ws: &[String]) -> Vec<&str> {
    ws.iter().map(String::as_str).collect()
}

fn bad(node: &Node) -> String {
    format!(
        "unsupported or ill-typed {:?} at {:?}",
        node.kind(),
        node.text_range()
    )
}
