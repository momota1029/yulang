//! A reference is a closed value and a separate effect family. Instantiate
//! the checked library syntax, never parse text interpolated from an author.
use super::super::super::yumark;
use super::*;
use rowan::{GreenNode, GreenNodeData, GreenToken, NodeOrToken};

impl Driver<'_> {
    pub(in super::super) fn load_references(
        &mut self,
        items: &[Node],
        anchors: &[usize],
        typeset: bool,
    ) -> Check<Node> {
        let source = self.lib.bundled(Module::References)?;
        let [value, label, template] = super::super::super::children(
            &source,
            [K::StructDeclaration, K::ActDeclaration, K::ActDeclaration],
        )?;
        let template = if typeset {
            template.green().into_owned()
        } else {
            // Only the typesetting preamble installs layout::reference.
            // Drop its companion member once, before instantiating names.
            let [_, body] = super::super::super::children(
                &template,
                [K::TypeExpression, K::IndentedStatementBlock],
            )?;
            let getter = body
                .children()
                .find(|stmt| {
                    stmt.kind() == K::Statement
                        && stmt
                            .descendants()
                            .find(|p| p.kind() == K::IdentifierPattern)
                            .is_some_and(|p| identifier(&p).as_deref() == Ok("get"))
                })
                .ok_or_else(|| unsupported(&body))?;
            let body_without_get = body.green().remove_child(getter.index());
            template
                .green()
                .replace_child(body.index(), body_without_get.into())
        };
        let catalog = &mut self.effects.catalog;
        let base = self.lib.exports.acts.len();
        catalog.declare(&label, &self.types, base, None)?;
        for &i in anchors {
            let site = &items[i];
            let name = yumark::anchor_name(site).ok_or_else(|| unsupported(site))?;
            let act = Node::new_root(instantiate(&template, &name));
            catalog
                .declare_reference(&act, &self.types, base, i, site, &name)
                .map_err(|e| self.link.unwrap().locate(site, e))?;
        }
        Ok(value)
    }
}

fn instantiate(template: &GreenNodeData, name: &str) -> GreenNode {
    GreenNode::new(
        template.kind(),
        template.children().map(|child| match child {
            NodeOrToken::Node(n) => instantiate(n, name).into(),
            NodeOrToken::Token(t)
                if (t.kind() == K::Identifier.into() || t.kind() == K::StringText.into())
                    && t.text() == "target" =>
            {
                GreenToken::new(t.kind(), name).into()
            }
            NodeOrToken::Token(t) if t.kind() == K::Identifier.into() && t.text() == "register" => {
                GreenToken::new(t.kind(), yumark::REGISTER).into()
            }
            _ => child.to_owned(),
        }),
    )
}
