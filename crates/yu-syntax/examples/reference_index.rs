//! Index public declarations and their direct public bindings in lib/std.
//! This source index omits imports, inferred types and impl bodies.
use serde_json::{Value, json};
use std::{
    fs,
    io::{self, Write},
    path::{Path, PathBuf},
    sync::Arc,
};
use yu_syntax::{SyntaxEnvironment, SyntaxKind as K, SyntaxNode as Node, parse_file, scan_header};

// Use the same imported operators and dependency order as the library
// packer without building the compiler or running any of the sources.
#[path = "../../yu-core/src/effect/nominal/syntax/prelude/imports.rs"]
mod imports;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib/std");
    let mut paths = Vec::new();
    collect(&root, &mut paths)?;
    paths.sort();

    let prelude = fs::read_to_string(root.join("prelude.yu"))?;
    let testing = fs::read_to_string(root.join("testing.yu"))?;
    let header = scan_header(prelude.as_str().into());
    let test_header = scan_header(testing.as_str().into());
    let base = Arc::new(imports::environment(&prelude, &header, None).expect("prelude operators"));
    let standard = Arc::new(
        imports::environment(&prelude, &header, Some((&testing, &test_header)))
            .expect("standard operators"),
    );

    let mut entries = Vec::new();
    for path in paths {
        let file = path
            .strip_prefix(&root)?
            .to_str()
            .ok_or("expected a UTF-8 path")?
            .replace('\\', "/");
        let (source, env) = match file.as_str() {
            "prelude.yu" => (prelude.as_str().into(), Arc::default()),
            "testing.yu" => (testing.as_str().into(), base.clone()),
            _ => (fs::read_to_string(&path)?.into(), standard.clone()),
        };
        entries.extend(index(&file, source, env)?);
    }
    let mut out = io::BufWriter::new(io::stdout().lock());
    serde_json::to_writer(&mut out, &entries)?;
    writeln!(out)?;
    out.flush()?;
    Ok(())
}

fn collect(dir: &Path, files: &mut Vec<PathBuf>) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let kind = entry.file_type()?;
        if kind.is_dir() {
            collect(&entry.path(), files)?;
        } else if kind.is_file() && entry.path().extension().is_some_and(|e| e == "yu") {
            files.push(entry.path());
        }
    }
    Ok(())
}

fn index(file: &str, source: Arc<str>, env: Arc<SyntaxEnvironment>) -> Result<Vec<Value>, String> {
    let parsed = parse_file(source.clone(), Arc::new(scan_header(source.clone())), env);
    if let Some(error) = parsed.structural_recoveries().first() {
        return Err(format!("{file}: {error:?}"));
    }
    if let Some(error) = parsed
        .syntax_diagnostics()
        .map_err(|e| format!("{file}: {e:?}"))?
        .first()
    {
        return Err(format!("{file}: {error:?}"));
    }
    let root = Node::new_root(parsed.green().clone());
    if root.text() != source.as_ref() {
        return Err(format!("{file}: incomplete syntax tree"));
    }

    let mut entries = Vec::new();
    let mut line = 1;
    let mut cursor = 0;
    for declaration in root.children().filter(public) {
        let mut members = Vec::new();
        direct_members(&declaration, &mut members);
        let mut parent = None;
        for item in std::iter::once(declaration).chain(members) {
            let start = usize::from(item.text_range().start());
            line += source[cursor..start].matches('\n').count();
            cursor = start;
            let owner = if item.kind() == K::BindingStatement {
                item.first_child()
                    .filter(|h| h.kind() == K::BindingHeader)
                    .ok_or_else(|| format!("{file}:{line}: missing binding header"))?
            } else {
                item.clone()
            };
            let name = name(&owner)
                .ok_or_else(|| format!("{file}:{line}: unsupported public declaration"))?;
            let mut entry = json!({
                "file": file, "line": line, "name": name,
                "header": header(&owner, &source), "doc": documentation(&item, &source)
            });
            if let Some(parent) = &parent {
                entry["owner"] = json!(parent);
            } else {
                parent = Some(name);
            }
            entries.push(entry);
        }
    }
    Ok(entries)
}

fn public(item: &Node) -> bool {
    item.kind() != K::UseDeclaration && item.first_token().is_some_and(|t| t.kind() == K::PubKw)
}

// Only descend through the syntactic wrappers of a declaration body.
// An impl, a method body or a local block starts another scope.
fn direct_members(node: &Node, members: &mut Vec<Node>) {
    for child in node.children() {
        match child.kind() {
            K::DeclarationCompanion
            | K::DeclarationCompanionIndentedBody
            | K::IndentedStatementBlock
            | K::BracedStatementBlockExpression
            | K::Statement => direct_members(&child, members),
            K::BindingStatement if public(&child) => members.push(child),
            _ => {}
        }
    }
}

fn header(owner: &Node, source: &str) -> String {
    // Stop only at a direct delimiter. An '=' inside a default
    // argument or a ':' inside a parameter belongs to the pattern.
    let end = owner
        .children_with_tokens()
        .find(|e| {
            matches!(
                e.kind(),
                K::Equals
                    | K::Colon
                    | K::LBrace
                    | K::DeclarationCompanion
                    | K::BracedStatementBlockExpression
            )
        })
        .map_or(owner.text_range().end(), |e| e.text_range().start());
    source[usize::from(owner.text_range().start())..usize::from(end)]
        .trim_end()
        .replace("\r\n", "\n")
}

fn name(item: &Node) -> Option<String> {
    let (owner, kind) = match item.kind() {
        K::BindingHeader => {
            let pattern = item.first_child()?;
            if let Some(field) = pattern.children().find(|n| n.kind() == K::PatternFieldTail) {
                return field
                    .children_with_tokens()
                    .find(|t| t.kind() == K::Identifier)
                    .map(|t| t.to_string());
            }
            let mut head = pattern.first_child()?;
            // Parentheses allow a keyword as a name, e.g. pub (mod) x y.
            if head.kind() == K::ParenthesizedPattern && head.children().count() == 1 {
                head = head.first_child()?.first_child()?;
            }
            if head.kind() != K::IdentifierPattern {
                return None;
            }
            (head, K::Identifier)
        }
        K::OperatorHeader => (
            item.children().find(|n| n.kind() == K::OperatorName)?,
            K::Operator,
        ),
        K::ActDeclaration | K::RoleDeclaration => (
            item.children().find(|n| n.kind() == K::TypeExpression)?,
            K::Identifier,
        ),
        K::StructDeclaration | K::EnumDeclaration | K::TypeDeclaration | K::ErrorDeclaration => {
            (item.clone(), K::Identifier)
        }
        _ => return None,
    };
    owner
        .children_with_tokens()
        .find(|e| e.kind() == kind)
        .map(|e| e.to_string())
}

fn documentation(item: &Node, source: &str) -> String {
    // §1.2. Adjacent leading documents are siblings. Only a binding's
    // direct children can attach a line doc to the declaration itself.
    let mut docs = Vec::new();
    let mut next = item
        .parent()
        .filter(|n| n.kind() == K::Statement)
        .unwrap_or_else(|| item.clone());
    while let Some(prev) = next.prev_sibling().and_then(|n| {
        if n.kind() == K::BlockStatementSeparator {
            n.prev_sibling()
        } else {
            Some(n)
        }
    }) {
        let doc = if prev.kind() == K::Statement {
            prev.first_child()
        } else {
            Some(prev.clone())
        };
        let Some(doc) = doc.filter(|d| d.kind() == K::DocCommentDeclaration) else {
            break;
        };
        let gap =
            &source[usize::from(doc.text_range().end())..usize::from(next.text_range().start())];
        if !gap.trim().is_empty() || gap.matches('\n').count() != 1 {
            break;
        }
        docs.push(doc);
        next = prev;
    }
    docs.reverse();
    if item.kind() == K::BindingStatement {
        docs.extend(
            item.children()
                .filter(|n| n.kind() == K::DocCommentDeclaration),
        );
    }
    docs.iter()
        .filter_map(|d| d.children().find(|n| n.kind() == K::YmDoc))
        .map(|doc| doc.to_string().trim().replace("\r\n", "\n"))
        .collect::<Vec<_>>()
        .join("\n")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn adjacent_and_attached_docs_stay_with_their_owners() {
        let source = concat!(
            "-- standalone\r\n\r\n",
            "---\r\n見出し\r\n---\r\n",
            "-- more\r\n",
            "pub f({a=1}, x: int): int = -- body\r\n    x\r\n",
            "pub g x = x -- trailing\r\n",
            "-- orphan\r\n\r\n",
            "pub struct point {x: int, -- field\r\n}\r\n",
        );
        let entries = index("sample.yu", source.into(), Arc::default()).unwrap();
        assert_eq!(entries.len(), 3);
        assert_eq!(
            entries[0],
            json!({
                "file": "sample.yu", "line": 7, "name": "f",
                "header": "pub f({a=1}, x: int): int", "doc": "見出し\nmore\nbody"
            })
        );
        assert_eq!(entries[1]["doc"], "trailing");
        assert_eq!(entries[2]["doc"], "");
    }

    #[test]
    fn indexes_direct_members_only_in_public_scopes() {
        let source = concat!(
            "pub prefix (-) 8.0.0 = negate\n",
            "pub use example::value\n",
            "my private = 1\nour local = 2\n",
            "pub (mod) x y = x\n",
            "pub host act out:\n    -- leading\n    pub write: str -> () -- trailing\n",
            "pub type ref 'a with:\n    pub r.get() = r\n",
            "    impl Foo:\n        pub r.ignored = r\n",
            "our type local with:\n    pub r.also_ignored = r\n",
            "pub enum opt 'a = nil | just 'a\n",
            "pub role Add 'a:\n    our x.add: 'a -> 'a\n",
        );
        let entries = index("sample.yu", source.into(), Arc::default()).unwrap();
        let names: Vec<_> = entries
            .iter()
            .map(|e| e["name"].as_str().unwrap())
            .collect();
        assert_eq!(
            names,
            ["-", "mod", "out", "write", "ref", "get", "opt", "Add"]
        );
        assert_eq!(entries[0]["header"], "pub prefix (-) 8.0.0");
        assert_eq!(entries[3]["owner"], "out");
        assert_eq!(entries[3]["header"], "pub write: str -> ()");
        assert_eq!(entries[4]["header"], "pub type ref 'a");
        assert_eq!(entries[5]["header"], "pub r.get()");
        assert_eq!(entries[5]["owner"], "ref");
        assert_eq!(entries[3]["doc"], "leading\ntrailing");
    }

    #[test]
    fn recovery_is_not_a_partial_index() {
        let error = index(
            "broken.yu",
            "pub good = 1\npub bad = (".into(),
            Arc::default(),
        )
        .unwrap_err();
        assert!(error.starts_with("broken.yu:"));
    }
}
