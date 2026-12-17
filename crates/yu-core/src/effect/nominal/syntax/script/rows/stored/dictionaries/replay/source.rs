//! Translate the initialization fragment directly from a fresh CST. The
//! encoder never computes a tuple index, a captured name, a projection,
//! a destination slot, or the expected position of a function at runtime.
//! Fail on unmodelled initializer nodes instead of pretending they are data.
use super::*;
use crate::effect::nominal::syntax::children;

fn name(n: &Node) -> String {
    identifier(n).unwrap()
}

fn lambda(n: &Node) -> Vec<String> {
    assert_eq!(n.kind(), K::LambdaExpression);
    let mut params = Vec::new();
    for t in tokens(n) {
        match t.kind() {
            K::Identifier => params.push(t.text().to_owned()),
            K::Backslash | K::Arrow => (),
            _ => panic!("unsupported lambda parameter {t:?}"),
        }
    }
    assert!(!params.is_empty());
    params
}

fn spine(items: impl Iterator<Item = String>, tail: &str) -> String {
    items
        .collect::<Vec<_>>()
        .into_iter()
        .rev()
        .fold(tail.to_owned(), |rest, item| format!("({item} {rest})"))
}

fn pattern(node: Node) -> String {
    match node.kind() {
        K::IdentifierPattern => match name(&node).as_str() {
            "_" => ".skip".into(),
            n => format!("(.name {n:?})"),
        },
        K::ParenthesizedPattern => spine(
            node.children().map(|p| {
                assert_eq!(p.kind(), K::Pattern);
                format!(".tuple {}", pattern(single(&p).unwrap()))
            }),
            ".skip",
        ),
        K::RecordPattern => spine(
            node.children().map(|p| {
                assert_eq!(p.kind(), K::RecordPatternField);
                assert!(p.first_child().is_none());
                let n = name(&p);
                format!(".field {n:?} (.name {n:?})")
            }),
            ".skip",
        ),
        _ => panic!("unmodelled binder {node:?}"),
    }
}

fn field(stmt: Node) -> String {
    let chain = one(&stmt, K::OperatorChain).unwrap();
    let [left, right] =
        children(&chain, [K::IdentifierExpression, K::ColonApplicationTail]).unwrap();
    let value = term(one(&right, K::OperatorChain).unwrap());
    format!(".field {:?} {value}", name(&left))
}

fn term(chain: Node) -> String {
    assert_eq!(chain.kind(), K::OperatorChain);
    let mut parts = chain.children().peekable();
    let head = parts.next().unwrap();
    let mut out = match head.kind() {
        K::IntegerLiteral => ".empty".into(),
        K::LambdaExpression => format!("(.lambda {} {:?})", start(&head), lambda(&head)),
        K::ParenthesizedExpression if !tokens(&head).any(|t| t.kind() == K::Comma) => {
            term(one(&head, K::OperatorChain).unwrap())
        }
        K::ParenthesizedExpression | K::ListExpression => {
            let cons = if head.kind() == K::ListExpression {
                "list"
            } else {
                "tuple"
            };
            spine(
                head.children().map(|x| format!(".{cons} {}", term(x))),
                ".empty",
            )
        }
        K::BracedStatementBlockExpression => {
            assert!(
                head.children()
                    .any(|s| s.kind() == K::BlockStatementSeparator)
            );
            spine(
                head.children()
                    .filter(|s| s.kind() != K::BlockStatementSeparator)
                    .map(field),
                ".empty",
            )
        }
        K::IdentifierExpression => {
            let mut symbol = name(&head);
            if let Some(tail) = parts.next_if(|n| n.kind() == K::PathTail) {
                symbol += "::";
                symbol += &name(&tail);
            }
            // Resolved unary enum constructors in this corpus. Resolving
            // arbitrary namespaces is deliberately outside the certificate.
            if matches!(symbol.as_str(), "just" | "wrap::make") {
                let arg = parts.next().unwrap();
                assert_eq!(arg.kind(), K::MlArgument);
                format!("(.wrap {})", term(one(&arg, K::OperatorChain).unwrap()))
            } else {
                assert!(!symbol.contains("::"));
                format!("(.ref {} {symbol:?})", start(&head))
            }
        }
        _ => panic!("unmodelled expression {head:?}"),
    };
    for part in parts {
        assert!(matches!(part.kind(), K::MlArgument | K::CallTail));
        assert!(part.first_child().is_some());
        for arg in part.children() {
            out = format!("(.apply {out} {})", term(arg));
        }
    }
    out
}

fn requests(slots: &Slots) -> String {
    let terms: Vec<_> = slots
        .iter()
        .map(|request| match request {
            None => "none".into(),
            Some(pair) => format!("some {pair:?}"),
        })
        .collect();
    format!("[{}]", terms.join(", "))
}

fn binding(sample: &Sample, lhs: &Node, rhs: &Node) -> String {
    let declared = single(lhs).unwrap();
    let name = match &sample.projection {
        Some(n) => n.clone(),
        None => name(&declared),
    };
    let pattern = pattern(declared);
    let rhs = term(one(rhs, K::OperatorChain).unwrap());
    let opened: Vec<_> = sample
        .opened
        .iter()
        .map(|(site, inputs)| format!("({site}, {})", requests(inputs)))
        .collect();
    let remaining = requests(&sample.remaining);
    format!(
        "⟨{rhs}, {pattern}, {name:?}, ⟨[{}], {remaining}⟩, {:?}⟩",
        opened.join(", "),
        sample.groups
    )
}

fn declaration(lhs: &Node, rhs: &Node) -> String {
    let mut pats = lhs.children();
    let declared = pats.next().unwrap();
    assert_eq!(declared.kind(), K::IdentifierPattern);
    let n = name(&declared);
    let params: Vec<_> = pats
        .map(|p| {
            assert_eq!(p.kind(), K::PatternMlApplicationTail);
            name(&one(&one(&p, K::Pattern).unwrap(), K::IdentifierPattern).unwrap())
        })
        .collect();
    if !params.is_empty() {
        return format!(".declare {n:?} false {} {params:?}", start(rhs));
    }
    let value = single(&one(rhs, K::OperatorChain).unwrap()).unwrap();
    if value.kind() == K::IdentifierExpression {
        return format!(".alias {n:?} {:?}", name(&value));
    }
    format!(".declare {n:?} true {} {:?}", start(&value), lambda(&value))
}

pub(super) fn record(root: &Node, samples: &[Sample], out: &mut String) {
    let last = samples
        .iter()
        .map(|s| s.position)
        .max()
        .expect("no observations");
    let mut commands = vec![];
    let mut count = 0;
    for item in root
        .children()
        .take_while(|node| start(node) <= last)
        .filter(|n| n.kind() == K::BindingStatement)
    {
        let [header, body] = children(&item, [K::BindingHeader, K::BindingBody]).unwrap();
        let lhs = one(&header, K::Pattern).unwrap();
        let position = start(&item);
        let mut pending = vec![];
        for sample in samples.iter().filter(|s| s.position == position) {
            let b = binding(sample, &lhs, &body);
            let o = sample.result.as_ref().unwrap();
            assert!(!o.locations.is_empty());
            assert!(!o.entries.is_empty());
            let before = commands.join(", ");
            let locations = o.locations.join(", ");
            let entries = o.entries.join(", ");
            let call = format!("check [{before}] {b} ⟨[{locations}], [{entries}]⟩");
            out.push_str(&format!("example : {call} = true := by decide +kernel\n"));
            // Change one input or observation at a time. Include checks
            // where the runtime search path alone is still identical.
            let mut reject = |label: &str, wrong: String| {
                assert_ne!(wrong, call);
                out.push_str(&format!(
                    "-- {label}\nexample : {wrong} = false := by decide +kernel\n"
                ));
            };
            reject(
                "missing slot",
                format!("check [{before}] {b} ⟨[{locations}], []⟩"),
            );
            reject(
                "duplicated slot",
                format!("check [{before}] {b} ⟨[{locations}], [{entries}, {entries}]⟩"),
            );
            if let Some(tail) = locations.strip_prefix("⟨[.payload]") {
                reject(
                    "misplaced payload",
                    format!("check [{before}] {b} ⟨[⟨[]{tail}], [{entries}]⟩"),
                );
            }
            if locations.contains(".captured ") {
                let moved = locations.replacen(".captured ", ".field ", 1);
                reject(
                    "wrong carrier",
                    format!("check [{before}] {b} ⟨[{moved}], [{entries}]⟩"),
                );
                let renamed = before.replacen(r#"["f", "y"]"#, r#"["first", "y"]"#, 1);
                if renamed != before {
                    reject(
                        "source parameter",
                        format!("check [{renamed}] {b} ⟨[{locations}], [{entries}]⟩"),
                    );
                }
            }
            if entries.contains("⟨[], 1, 0⟩") {
                let altered = entries.replacen("⟨[], 1, 0⟩", "⟨[], 0, 0⟩", 1);
                reject(
                    "old slot",
                    format!("check [{before}] {b} ⟨[{locations}], [{altered}]⟩"),
                );
            }
            if sample.opened.len() == 1 && b.starts_with("⟨(.field ") && b.contains("(.ref ") {
                let mut wrong = sample.clone();
                wrong.opened.first_mut().unwrap().0 = 0;
                let input = binding(&wrong, &lhs, &body);
                reject(
                    "source use site",
                    format!("check [{before}] {input} ⟨[{locations}], [{entries}]⟩"),
                );
            }
            if sample.projection.is_some()
                && sample.opened.len() == 2
                && sample.remaining.len() == 2
                && !b.contains("(.lambda ")
            {
                let mut wrong = sample.clone();
                wrong.remaining.reverse();
                let input = binding(&wrong, &lhs, &body);
                reject(
                    "swapped producer identity",
                    format!("check [{before}] {input} ⟨[{locations}], [{entries}]⟩"),
                );
            }
            pending.push(format!(".store {b}"));
            count += 1;
        }
        if pending.is_empty() {
            commands.push(declaration(&lhs, &body));
        } else {
            commands.extend(pending);
        }
    }
    assert_eq!(samples.len(), count);
}
