//! Read registrations from the unmodified source. Only a direct reference
//! in the entry file's tools() body may expose a function.
use std::{collections::HashMap, ops::Range, sync::Arc};
use yu_syntax::{SyntaxKind as K, SyntaxNode as Node, SyntaxToken};

#[derive(Debug)]
pub struct Declaration {
    pub name: String,
    pub function: String,
    pub input: String,
    pub description: Arc<str>,
    pub params: Arc<[(String, String, String)]>,
    pub registration: Range<usize>,
}

#[derive(Debug)]
pub struct Input {
    pub name: String,
    // Aliases of a tool share these docs and fields until serialization.
    description: Arc<str>,
    pub params: Arc<[(String, String, String)]>,
    pub derives: Range<usize>,
    pub after_struct: usize,
}

// App-local overload for the three-argument Yumark command. Only the
// command name needs a suffix. Argument source ranges and evaluation
// order stay intact, including nested calls, strings and comments.
pub fn editable_editors(root: &Node) -> impl Iterator<Item = usize> {
    root.descendants().filter_map(|node| {
        if node.kind() != K::YmInlineRef || token(&node, K::YmBackslash).is_none() {
            return None;
        }
        let name = token(&node, K::Identifier)?;
        if name.text() != "editor" {
            return None;
        }
        let args = only(&node, K::YmYulangArgs)?;
        if args
            .children()
            .filter(|n| n.kind() == K::OperatorChain)
            .count()
            != 3
            || node
                .ancestors()
                .any(|n| n.kind() == K::DocCommentDeclaration)
        {
            return None;
        }
        Some(name.text_range().end().into())
    })
}

pub fn declarations(root: &Node, source: &str) -> Result<(Vec<Declaration>, Vec<Input>), String> {
    let mut bindings = HashMap::<String, Vec<Node>>::new();
    let mut structs = HashMap::new();
    let mut inputs = Vec::new();
    for item in root.children() {
        match item.kind() {
            K::BindingStatement => {
                if let Some(name) = pattern(&item)
                    .and_then(|p| p.first_child())
                    .and_then(|n| identifier(&n, K::IdentifierPattern))
                {
                    bindings.entry(name).or_default().push(item);
                }
            }
            K::StructDeclaration => {
                let name = token(&item, K::Identifier)
                    .ok_or("expected a struct name")?
                    .text()
                    .to_owned();
                let derives = derive_range(&item).map_err(|e| format!("struct {name}: {e}"))?;
                let index = if let Some(derives) = derives {
                    if !valid_name(&name) {
                        return Err(format!("expected an ASCII input struct name: {name}"));
                    }
                    let params =
                        fields(&item, source).map_err(|error| format!("struct {name}: {error}"))?;
                    inputs.push(Input {
                        name: name.clone(),
                        description: description(&item, source).into(),
                        params: params.into(),
                        derives,
                        after_struct: item.text_range().end().into(),
                    });
                    Some(inputs.len() - 1)
                } else {
                    None
                };
                if let Some(old) = structs.insert(name.clone(), index)
                    && (index.is_some() || old.is_some())
                {
                    return Err(format!("duplicate input struct {name}"));
                }
            }
            _ => {}
        }
    }
    let Some(registries) = bindings.get("tools") else {
        return Ok((Vec::new(), inputs));
    };
    let [binding] = &registries[..] else {
        return Err("expected a single top-level tools binding".into());
    };
    let calls = registry(binding).ok_or(r#"expected my tools() = mcp::tool "name" function"#)?;
    let mut result = Vec::new();
    for item in calls {
        let (name, function, registration) = reference(&item).ok_or_else(|| {
            format!(
                r#"expected mcp::tool "name" function at byte {}"#,
                usize::from(item.text_range().start())
            )
        })?;
        if result.iter().any(|d: &Declaration| d.name == name) {
            return Err(format!("duplicate tool name: {name}"));
        }
        let Some([target]) = bindings.get(&function).map(Vec::as_slice) else {
            return Err(format!(
                "tool {name} requires a unique top-level function {function} in this file"
            ));
        };
        let input = input_type(target).ok_or_else(|| {
            format!("tool {name} requires one named parameter annotated with a local input struct on {function}")
        })?;
        let Some(Some(index)) = structs.get(&input) else {
            return Err(format!(
                "tool {name} requires a top-level struct {input} with derives mcp::Input in this file"
            ));
        };
        result.push(Declaration {
            name,
            function,
            input,
            description: inputs[*index].description.clone(),
            params: inputs[*index].params.clone(),
            registration,
        });
    }
    Ok((result, inputs))
}

fn registry(binding: &Node) -> Option<Vec<Node>> {
    token(&child(binding, K::BindingHeader)?, K::MyKw)?;
    let terms: Vec<_> = pattern(binding)?.children().collect();
    let [_, call] = &terms[..] else { return None };
    if call.kind() != K::PatternCallTail || call.first_child().is_some() {
        return None;
    }
    let body = child(binding, K::BindingBody)?;
    if let Some(block) = only(&body, K::IndentedStatementBlock) {
        block
            .children()
            .filter(|n| n.kind() != K::BlockStatementSeparator)
            .map(|stmt| only(&stmt, K::OperatorChain))
            .collect()
    } else {
        Some(vec![only(&body, K::OperatorChain)?])
    }
}

fn reference(item: &Node) -> Option<(String, String, Range<usize>)> {
    let parts: Vec<_> = item.children().collect();
    let [module, path, name, function] = &parts[..] else {
        return None;
    };
    if item.kind() != K::OperatorChain
        || identifier(module, K::IdentifierExpression)? != "mcp"
        || identifier(path, K::PathTail)? != "tool"
        || name.kind() != K::MlArgument
        || function.kind() != K::MlArgument
    {
        return None;
    }
    let literal = only(&only(name, K::OperatorChain)?, K::StringLiteral)?;
    let name = literal.to_string();
    let name = name.strip_prefix('"')?.strip_suffix('"')?;
    if !valid_name(name) {
        return None;
    }
    let target = only(&only(function, K::OperatorChain)?, K::IdentifierExpression)?;
    // The first node can own a newline, comment or indentation. Leave
    // that trivia in place when substituting the registration.
    let start = token(module, K::Identifier)?.text_range().start();
    let end = token(&target, K::Identifier)?.text_range().end();
    Some((
        name.into(),
        identifier(&target, K::IdentifierExpression)?,
        start.into()..end.into(),
    ))
}

fn input_type(function: &Node) -> Option<String> {
    child(function, K::BindingBody)?;
    let pattern = pattern(function)?;
    let mut tails = pattern.children().skip(1);
    let args = tails.next()?;
    if let Some(result) = tails.next()
        && (result.kind() != K::PatternTypeAnnotation || tails.next().is_some())
    {
        return None;
    }
    let param = match args.kind() {
        K::PatternCallTail => only(&args, K::Pattern)?,
        K::PatternMlApplicationTail => {
            let group = only(&only(&args, K::Pattern)?, K::ParenthesizedPattern)?;
            if token(&group, K::Comma).is_some() {
                return None;
            }
            only(&group, K::Pattern)?
        }
        _ => return None,
    };
    let parts: Vec<_> = param.children().collect();
    let [id, annotation] = &parts[..] else {
        return None;
    };
    if identifier(id, K::IdentifierPattern)? == "_" || annotation.kind() != K::PatternTypeAnnotation
    {
        return None;
    }
    simple_type(annotation)
}

// The host replaces only this clause. Removing a shared clause would
// also delete unrelated role requests such as Eq.
fn derive_range(record: &Node) -> Result<Option<Range<usize>>, &'static str> {
    let mut found = None;
    for clause in record.children().filter(|n| n.kind() == K::DerivesClause) {
        for ty in clause.children().filter(|n| n.kind() == K::TypeExpression) {
            if identifier(&ty, K::TypeExpression).as_deref() == Some("mcp")
                && let Some(tail) = child(&ty, K::TypePathTail)
                && identifier(&tail, K::TypePathTail).as_deref() == Some("Input")
            {
                if found.is_some()
                    || only(&ty, K::TypePathTail).is_none()
                    || only(&clause, K::TypeExpression).is_none()
                    || token(&clause, K::ViaKw).is_some()
                {
                    return Err("expected a separate derives mcp::Input clause");
                }
                found = Some(clause.text_range().into());
            }
        }
    }
    Ok(found)
}

fn fields(record: &Node, source: &str) -> Result<Vec<(String, String, String)>, String> {
    if child(record, K::DeclarationTypeParameterList).is_some()
        || (token(record, K::LBrace).is_none() && token(record, K::Colon).is_none())
    {
        return Err("expected a non-generic struct with named fields".into());
    }
    let mut fields = Vec::new();
    for field in record.children().filter(|n| n.kind() == K::StructField) {
        let name = identifier(&field, K::StructField).ok_or("expected an ASCII field name")?;
        let ty = simple_type(&field)
            .filter(|t| matches!(t.as_str(), "str" | "int" | "bool"))
            .ok_or_else(|| format!("field {name} must be str, int or bool"))?;
        if fields.iter().any(|(other, _, _)| other == &name) {
            return Err(format!("duplicate field {name}"));
        }
        fields.push((name, ty, description(&field, source)));
    }
    Ok(fields)
}

fn valid_name(name: &str) -> bool {
    !name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

fn identifier(n: &Node, kind: K) -> Option<String> {
    if n.kind() != kind {
        return None;
    }
    let id = token(n, K::Identifier)?;
    valid_name(id.text()).then(|| id.text().to_owned())
}

fn simple_type(parent: &Node) -> Option<String> {
    let ty = child(parent, K::TypeExpression)?;
    if ty.first_child().is_some() {
        return None;
    }
    identifier(&ty, K::TypeExpression)
}

fn description(owner: &Node, source: &str) -> String {
    // §1.2: leading docs are adjacent siblings. A trailing field doc
    // belongs to the field. Do not descend into the body of a struct.
    let mut docs = Vec::new();
    let mut next = owner.clone();
    while let Some(doc) = next
        .prev_sibling()
        .filter(|d| d.kind() == K::DocCommentDeclaration)
    {
        let gap =
            &source[usize::from(doc.text_range().end())..usize::from(next.text_range().start())];
        if !gap.trim().is_empty() || gap.matches('\n').count() != 1 {
            break;
        }
        docs.push(doc.clone());
        next = doc;
    }
    docs.reverse();
    if owner.kind() == K::StructField {
        docs.extend(
            owner
                .children()
                .filter(|d| d.kind() == K::DocCommentDeclaration),
        );
    }
    docs.iter()
        .filter_map(|d| child(d, K::YmDoc))
        .map(|doc| doc.to_string().trim().replace("\r\n", "\n"))
        .filter(|s| !s.is_empty())
        .collect::<Vec<_>>()
        .join("\n")
}

fn pattern(binding: &Node) -> Option<Node> {
    child(&child(binding, K::BindingHeader)?, K::Pattern)
}

fn child(n: &Node, kind: K) -> Option<Node> {
    n.children().find(|c| c.kind() == kind)
}

fn only(n: &Node, kind: K) -> Option<Node> {
    let mut children = n.children();
    let first = children.next()?;
    (first.kind() == kind && children.next().is_none()).then_some(first)
}

fn token(n: &Node, kind: K) -> Option<SyntaxToken> {
    n.children_with_tokens()
        .find(|t| t.kind() == kind)?
        .into_token()
}

fn standard_syntax() -> Result<Arc<yu_syntax::SyntaxEnvironment>, String> {
    use std::hash::{DefaultHasher, Hash, Hasher};
    use yu_syntax::{
        SourceRevision, SyntaxDependencyProvenance as Origin, SyntaxDependencySlot as Slot,
        SyntaxEnvironment, SyntaxEnvironmentKey, scan_header,
    };

    // The declarations can contain ordinary operator expressions. Use the
    // same two syntax headers as the standard prelude, without running it.
    let mut hash = DefaultHasher::new();
    let headers = [
        include_str!("../../../lib/std/prelude.yu"),
        include_str!("../../../lib/std/testing.yu"),
    ]
    .map(|text| {
        text.hash(&mut hash);
        scan_header(text.into())
    });
    let environment = SyntaxEnvironment::from_imported_headers(
        SyntaxEnvironmentKey::from_fingerprint(hash.finish()),
        headers
            .iter()
            .enumerate()
            .map(|(i, h)| (Slot::from_index(i).unwrap(), h)),
        ["prelude", "std::testing"]
            .map(|name| Origin::new(name.into(), SourceRevision::UNTRACKED))
            .into(),
    )
    .map_err(|e| format!("failed to load standard syntax: {e:?}"))?;
    Ok(Arc::new(environment))
}

// Report positions only in the text the author can actually edit. Nodes
// can own the whitespace before the first token on the following line.
pub(super) fn at(source: &str, range: Range<usize>, reason: &str) -> String {
    let Some(tail) = source.get(range.start..) else {
        return reason.to_owned();
    };
    let before = &source[..source.len() - tail.trim_start().len()];
    let line = 1 + before.bytes().filter(|&b| b == b'\n').count();
    let prefix = before.rsplit('\n').next().unwrap();
    let column = 1 + prefix.chars().count();
    let start = before.len() - prefix.len();
    let lines = source
        .get(start..range.end)
        .unwrap_or("")
        .lines()
        .count()
        .clamp(1, 3);
    let snippet = source[start..]
        .lines()
        .take(lines)
        .collect::<Vec<_>>()
        .join("\n");
    format!("{line}:{column} · {reason}\n{}", snippet.trim())
}

pub fn parse(source: &str) -> Result<Node, String> {
    use std::sync::LazyLock;
    use yu_syntax::{SyntaxEnvironment, parse_file, scan_header};

    static STANDARD: LazyLock<Result<Arc<SyntaxEnvironment>, String>> =
        LazyLock::new(standard_syntax);
    let text: Arc<str> = source.into();
    let parsed = parse_file(text.clone(), Arc::new(scan_header(text)), STANDARD.clone()?);
    let diagnostics = parsed
        .syntax_diagnostics()
        .map_err(|e| format!("invalid syntax: {e:?}"))?;
    if let Some(error) = diagnostics.first() {
        return Err(at(source, error.primary().clone(), "syntax error"));
    }
    Ok(Node::new_root(parsed.green().clone()))
}

#[cfg(test)]
mod tests;
