//! One source tail per entry script. The root reader yields a handle;
//! only instantiating Render traverses the suspended block document.
use super::*;

pub(super) struct Reader {
    pub get: usize,
    pub role: Node,
    pub doc: Node,
    pub position: usize,
    pub parameters: Option<document::Parameters>,
    drawing: bool,
}

impl Driver<'_> {
    pub(super) fn load_manuscript(&mut self, doc: Node) -> Check<()> {
        let module = self
            .lib
            .parse(include_str!("../../../../../../../lib/std/yumark.yu").into())?;
        let [act, role] = super::super::children(&module, [K::ActDeclaration, K::RoleDeclaration])?;
        let catalog = &mut self.effects.catalog;
        catalog.declare(&act, &self.types, self.lib.exports.acts.len(), None)?;
        catalog.publish_imports(&module, "std::yumark");
        let get = catalog
            .operation("manuscript", "get", &act)?
            .ok_or_else(|| unsupported(&doc))?;
        self.effects.manuscript = Some(Reader {
            get,
            role,
            doc,
            position: 0,
            drawing: false,
            parameters: None,
        });
        Ok(())
    }

    pub(super) fn check_manuscript(&mut self, doc: &Node, position: Option<usize>) -> Check<()> {
        if doc.descendants().any(|n| n.kind() == K::YmMy) {
            return self.check_root(doc, position);
        }
        let mut walk = doc.preorder();
        while let Some(event) = walk.next() {
            let rowan::WalkEvent::Enter(n) = event else {
                continue;
            };
            if n.kind() != K::YmInlineRef {
                continue;
            }
            walk.skip_subtree();
            let expr = one(&n, K::OperatorChain)?;
            self.check_root(&expr, position)?;
        }
        Ok(())
    }

    pub(super) fn draw_manuscript(&mut self, env: &Env, format: Data, site: &Node) -> Check<Data> {
        let reader = self
            .effects
            .manuscript
            .as_mut()
            .ok_or_else(|| unsupported(site))?;
        if reader.drawing {
            return Err(unsupported(site));
        }
        let doc = reader.doc.clone();
        let mut local = Env::at(Some(reader.position));
        local.inherit(env);
        local.insert(super::super::yumark::FORMAT.into(), format);
        reader.drawing = true;
        let result = self.render_document(&mut local, &doc);
        self.effects.manuscript.as_mut().unwrap().drawing = false;
        result
    }
}
