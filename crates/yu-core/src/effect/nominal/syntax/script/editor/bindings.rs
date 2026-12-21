//! Lexical bindings stay available even in a recovered tree. Module-level
//! identities and visibility are refined by the regular linker in resolve.
use super::*;

pub(super) fn collect(
    out: &mut Vec<Symbol>,
    file: usize,
    root: &Node,
    surface: Option<&syntax::surface::Surface>,
) {
    let mut index = Bindings { out, file };
    if let Some(s) = surface {
        for &offset in &s.sites.anchors {
            if let Some(t) = root.token_at_offset(offset).right_biased() {
                index.add(t, "label", root, false, None);
            }
        }
    }
    for node in root.descendants() {
        match node.kind() {
            K::BindingHeader | K::YmMyBindingHead => index.binding(&node),
            K::LambdaExpression | K::CaseArm | K::CatchArm | K::ForStatement => {
                if node.kind() == K::LambdaExpression {
                    for token in tokens(&node).filter(is_name) {
                        index.add(token, "parameter", &node, true, None);
                    }
                }
                for p in node.children().filter(|p| p.kind() == K::Pattern) {
                    index.pattern(&p, &node, "parameter", true);
                }
            }
            K::StructDeclaration
            | K::TypeDeclaration
            | K::EnumDeclaration
            | K::RoleDeclaration
            | K::ActDeclaration
            | K::ModDeclaration => {
                let kind = if node.kind() == K::ModDeclaration {
                    "namespace"
                } else {
                    "type"
                };
                if let Some(name) = tokens(&node).find(is_name).or_else(|| {
                    let ty = node
                        .first_child()
                        .filter(|ty| ty.kind() == K::TypeExpression)?;
                    tokens(&ty).find(is_name)
                }) {
                    index.add(name, kind, &block(&node), false, None);
                }
            }
            _ => {}
        }
    }
}

fn block(node: &Node) -> Node {
    node.ancestors()
        .find(|n| {
            matches!(
                n.kind(),
                K::Root
                    | K::BracedStatementBlockExpression
                    | K::IndentedStatementBlock
                    | K::YmDoc
                    | K::ModDeclaration
                    | K::DeclarationCompanion
            )
        })
        .unwrap_or_else(|| node.clone())
}

fn is_name(t: &SyntaxToken) -> bool {
    matches!(t.kind(), K::Identifier | K::SigilIdentifier)
}

struct Bindings<'a> {
    out: &'a mut Vec<Symbol>,
    file: usize,
}

impl Bindings<'_> {
    fn add(
        &mut self,
        token: SyntaxToken,
        kind: &'static str,
        owner: &Node,
        local: bool,
        ty: Option<String>,
    ) {
        if token.text() == "_" || token.text().is_empty() {
            return;
        }
        let range = span(token.text_range());
        let mut scope = span(owner.text_range());
        if local || kind == "variable" {
            scope.start = range.start;
        }
        self.out.push(Symbol {
            file: self.file,
            name: token.text().into(),
            kind,
            range,
            scope,
            ty,
            local,
        });
    }

    fn binding(&mut self, head: &Node) {
        let Some(pattern) = head.first_child().filter(|n| n.kind() == K::Pattern) else {
            return;
        };
        let Some(statement) = head.parent() else {
            return;
        };
        let owner = block(&statement);
        let mut function = false;
        for tail in pattern
            .children()
            .filter(|n| matches!(n.kind(), K::PatternCallTail | K::PatternMlApplicationTail))
        {
            function = true;
            for arg in tail.children().filter(|c| c.kind() == K::Pattern) {
                self.pattern(&arg, &statement, "parameter", true);
            }
        }
        let kind = if function { "function" } else { "variable" };
        let local = !matches!(owner.kind(), K::Root | K::ModDeclaration);
        self.pattern(&pattern, &owner, kind, local);
    }

    fn pattern(&mut self, pattern: &Node, scope: &Node, kind: &'static str, local: bool) {
        let Ok(mut names) = syntax::binders::names(pattern) else {
            return;
        };
        for node in pattern
            .descendants()
            .filter(|n| matches!(n.kind(), K::IdentifierPattern | K::PatternAliasTail))
        {
            let Some(token) = tokens(&node).find(is_name) else {
                continue;
            };
            if names.remove(token.text()) {
                let annotation = node
                    .next_sibling()
                    .filter(|c| c.kind() == K::PatternTypeAnnotation)
                    .and_then(|n| n.first_child())
                    .map(|n| n.text().to_string());
                self.add(token, kind, scope, local, annotation);
                if names.is_empty() {
                    break;
                }
            }
        }
    }
}
