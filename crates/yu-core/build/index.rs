//! Lower the scalar Index implementation. Names are resolved here, not
//! pasted into Rust. A pattern payload can only be returned in its own
//! arm. The other possible result is an abort of type never.
#[path = "../src/effect/nominal/syntax/case_table.rs"]
mod case_table;
#[path = "../src/effect/nominal/syntax/message.rs"]
mod message;
use case_table::{Action, Context, Fault};
use std::{collections::HashMap, sync::Arc};
use yu_syntax::{SyntaxKind as K, SyntaxNode as Node, parse_file, scan_header};

type Check<T> = Result<T, String>;

fn render(action: &Action<String>) -> Check<&str> {
    match action {
        Action::Payload => Ok("Exit::Return(item)"),
        Action::Abort(code) => Ok(code),
        Action::Int(n) => Err(format!(
            "fixed integer {n} cannot implement a polymorphic index"
        )),
        Action::Bit(b) => Err(format!(
            "fixed boolean {b} cannot implement a polymorphic index"
        )),
        Action::Arg(_) => Err("index must return an element".into()),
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

    let cx = Library { tags, xs, i };
    let plan = case_table::lower(&cx, &arms, &HashMap::new())?;
    if !plan.unreachable.is_empty() {
        return Err("duplicate opt arm".into());
    }
    let (missing, found) = (plan.action(0), plan.action(1));
    let payload = if matches!(found, Action::Payload) {
        "item"
    } else {
        "_"
    };
    let (found, missing) = (render(found)?, render(missing)?);
    Ok(format!(
        "match list_get(xs, position) {{ Some({payload}) => {found}, None => {missing} }}"
    ))
}

struct Library<'a> {
    tags: [String; 2],
    xs: &'a str,
    i: &'a str,
}

impl Context for Library<'_> {
    type Error = String;
    type Message = String;

    fn fail(&self, node: &Node, fault: Fault) -> String {
        match fault {
            Fault::Missing(owner, tag) => format!("missing opt arm {owner}/{tag}"),
            _ => bad(node),
        }
    }

    fn resolve(&self, head: &Node, path: Option<&Node>) -> Check<(usize, usize)> {
        if words(head) != ["opt"] {
            return Err(bad(head));
        }
        let tail = path.ok_or_else(|| bad(head))?;
        let tokens = words(tail);
        let ["::", tag] = names(&tokens)[..] else {
            return Err(bad(tail));
        };
        self.tags
            .iter()
            .position(|t| t == tag)
            .map(|i| (0, i))
            .ok_or_else(|| bad(tail))
    }

    fn layout(&self, _: usize) -> (usize, &[Option<usize>]) {
        (1, &[None, Some(0)])
    }

    fn binder(&self, tail: &Node) -> Check<Option<String>> {
        if !matches!(
            tail.kind(),
            K::PatternMlApplicationTail | K::PatternCallTail
        ) {
            return Err(bad(tail));
        }
        let name = only(&only(tail, K::Pattern)?, K::IdentifierPattern)?;
        let parts = words(&name);
        let [x] = names(&parts)[..] else {
            return Err(bad(tail));
        };
        if x == self.xs || x == self.i || matches!(x, "true" | "false" | "builtin") {
            return Err(bad(tail));
        }
        Ok((x != "_").then(|| x.to_owned()))
    }

    fn abort(&self, expr: &Node, _: Option<&str>, _: &HashMap<String, usize>) -> Check<String> {
        abort(expr, self.xs, self.i)
    }
}

fn abort(expr: &Node, xs: &str, i: &str) -> Check<String> {
    let parts = message::parse(expr, |field| {
        let value = words(&field);
        if value == [i] {
            Ok(", position")
        } else if value == ["builtin", "::", "length", xs] {
            Ok(", xs.len()")
        } else {
            Err(field)
        }
    })
    .map_err(|node| bad(&node))?;
    let mut template = String::new();
    let mut args = String::new();
    for part in parts {
        match part {
            message::Part::Text(text) => {
                template.push_str(&text.replace('{', "{{").replace('}', "}}"));
            }
            message::Part::Value(arg) => {
                args.push_str(arg);
                template.push_str("{}");
            }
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
