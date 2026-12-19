//! One source tail per file. The root reader yields a handle;
//! only instantiating Render traverses the suspended block document.
use super::super::prelude::Module;
use super::*;
mod references;

pub(super) struct Reader {
    pub get: usize,
    pub emit: Option<usize>,
    sent: std::collections::HashSet<usize>,
    pub parameters: Option<document::Parameters>,
    #[cfg(all(feature = "pdf", not(target_arch = "wasm32")))]
    pub panel_calls: Vec<document::panels::Call>,
    // Only the parsed, hole-free literal is shared across draws. A session
    // already has this evidence in its private formula input slots.
    pub(super) literals: HashMap<Node, Arc<str>>,
    drawing: Vec<usize>,
}

impl Driver<'_> {
    // A renderer can be defined in a library with no manuscript of its own.
    // Its Render constraint still needs the declaration, but only a source
    // with a manuscript or chapters can provide the reader operation.
    pub(super) fn load_manuscript(&mut self, has_tail: bool) -> Check<Option<Node>> {
        let chapters = self.link.is_some_and(|link| link.has_chapters());
        let reader = has_tail || chapters;
        if !reader && !self.link.is_some_and(|link| link.uses_typeset()) {
            return Ok(None);
        }
        let module = self.lib.bundled(Module::Manuscript)?;
        let [act, role] = super::super::children(&module, [K::ActDeclaration, K::RoleDeclaration])?;
        if !reader {
            return Ok(Some(role));
        }
        let catalog = &mut self.effects.catalog;
        catalog.declare(&act, &self.types, self.lib.exports.acts.len(), None)?;
        catalog.publish_imports(&module, "std::yumark");
        let get = catalog
            .operation("manuscript", "get", &act)?
            .ok_or_else(|| unsupported(&act))?;
        let emit = if chapters {
            let source = self.lib.bundled(Module::Chapters)?;
            let family = one(&source, K::ActDeclaration)?;
            catalog.declare(&family, &self.types, self.lib.exports.acts.len(), None)?;
            catalog.publish_imports(&source, "std::yumark::chapters");
            let op = catalog
                .operation("chapter", "emit", &family)?
                .ok_or_else(|| unsupported(&family))?;
            self.globals
                .insert("emit".into(), Data::Operation(op, "chapter".into(), family));
            Some(op)
        } else {
            None
        };
        self.effects.manuscript = Some(Reader {
            get,
            emit,
            sent: Default::default(),
            literals: HashMap::new(),
            drawing: Vec::new(),
            parameters: None,
            #[cfg(all(feature = "pdf", not(target_arch = "wasm32")))]
            panel_calls: Vec::new(),
        });
        Ok(Some(role))
    }

    pub(super) fn check_manuscript(&mut self, doc: &Node, position: Option<usize>) -> Check<()> {
        if doc.descendants().any(|n| n.kind() == K::YmMy) {
            return self.check_root(doc, position);
        }
        let math = self
            .attached
            .layouts
            .get("math")
            .is_some_and(|l| l.arity == 0);
        let mut walk = doc.preorder();
        while let Some(event) = walk.next() {
            let rowan::WalkEvent::Enter(n) = event else {
                continue;
            };
            if n.kind() != K::YmInlineRef {
                continue;
            }
            walk.skip_subtree();
            let Some(expr) = self.manuscript_expression(&n)? else {
                continue;
            };
            // For this entire expression the source graph would introduce
            // just the provided nominal head, with no holes or demands.
            if math
                && let Some(n) = document::single_formula(&expr)
                && self.document_formula(&n).is_some()
            {
                #[cfg(test)]
                CLOSED.update(|n| n + 1);
                continue;
            }
            self.check_root(&expr, position)?;
        }
        Ok(())
    }

    pub(super) fn literal_formula(&mut self, n: &Node, value: &str) -> Expr {
        let value: Arc<str> = value.into();
        if let Some(reader) = &mut self.effects.manuscript
            && !reader.drawing.is_empty()
            && reader.parameters.is_none()
        {
            reader.literals.insert(n.clone(), value.clone());
        }
        Expr::Literal(Value::Text(value))
    }

    pub(super) fn send_chapter(&mut self, env: &Env, arg: Data, site: &Node) -> Check<Data> {
        let Data::Manuscript(doc) = arg else {
            return Err(mismatch(site));
        };
        if !self
            .link
            .zip(env.position)
            .is_some_and(|(l, i)| l.chapter_send(i, site, doc))
        {
            return Err(unsupported(site));
        }
        if !self.effects.manuscript.as_mut().unwrap().sent.insert(doc) {
            return Err(error(site, Cause::Duplicate("emit".into())));
        }
        Ok(Data::unit())
    }

    // Scoped and unscoped tails check the same references, including
    // when there is no draw. Only ordinary leaves have a Yulang RHS.
    pub(super) fn manuscript_expression(&self, site: &Node) -> Check<Option<Node>> {
        if let Some(position) = self.link.and_then(|l| l.chapter(site)) {
            self.require_chapter(position, site)?;
            return Ok(None);
        }
        one(site, K::OperatorChain).map(Some)
    }

    fn require_chapter(&self, position: usize, site: &Node) -> Check<()> {
        if self
            .effects
            .manuscript
            .as_ref()
            .is_some_and(|r| r.sent.contains(&position))
        {
            Ok(())
        } else {
            Err(error(site, Cause::Unknown("emit".into())))
        }
    }

    pub(super) fn draw_chapter(
        &mut self,
        env: &Env,
        format: Data,
        position: usize,
        site: &Node,
    ) -> Check<Data> {
        self.require_chapter(position, site)?;
        self.draw_manuscript(env, format, position, site)
    }

    pub(super) fn draw_manuscript(
        &mut self,
        env: &Env,
        format: Data,
        position: usize,
        site: &Node,
    ) -> Check<Data> {
        let reader = self
            .effects
            .manuscript
            .as_ref()
            .ok_or_else(|| unsupported(site))?;
        if reader.drawing.contains(&position) {
            return Err(unsupported(site));
        }
        let doc = self.link.unwrap().document(position).clone();
        // Drawing a document can force the unfinished expression before
        // its lexical check. Solve the editor hole first in the private
        // completion revision, with the original chapter's imports.
        if self
            .selections
            .is_some_and(|query| query.targets_manuscript(&doc))
        {
            self.check_manuscript(&doc, Some(position))?;
        }
        let mut local = Env::at(Some(position));
        local.inherit(env);
        local.insert(super::super::yumark::FORMAT.into(), format);
        self.effects
            .manuscript
            .as_mut()
            .unwrap()
            .drawing
            .push(position);
        let result = self
            .render_document(&mut local, &doc)
            .map_err(|e| self.locate(&doc, e));
        self.effects.manuscript.as_mut().unwrap().drawing.pop();
        result
    }
}

#[cfg(test)]
thread_local! {
    static CLOSED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[test]
fn only_whole_constant_formulas_discharge_the_lexical_check() {
    let header = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/yumark_sites.yu"
    ));
    let source = format!(
        r#"{header}my ping s = {{ say s; '$z$ }}
my draw () = (html {{site:"",}}).render (manuscript::get())
say (draw())
say (draw())
...
$x$ and $\ping("hole")$

$$y$$"#
    );
    let run = |script: &Script| {
        let mut bytes = Vec::new();
        script.run(&mut bytes, 512).unwrap();
        String::from_utf8(bytes).unwrap()
    };
    CLOSED.set(0);
    let lib = Prelude::standard().unwrap();
    let ordinary = lib.compile_script(source.as_str().into()).unwrap();
    let expected = run(&ordinary);
    assert_eq!(CLOSED.get(), 2);
    assert_eq!(expected.matches("hole\n").count(), 2);
    assert_eq!(expected.matches("<mi>z</mi>").count(), 2);
    CLOSED.set(0);
    let mut session = ManuscriptSession::new(std::path::Path::new("paper.yu"), "html", "site");
    let (script, reused) = session.compile(source.as_str().into(), |_| {}).unwrap();
    assert!(!reused);
    assert_eq!(CLOSED.get(), 2);
    assert_eq!(run(script), expected);
    let edited = source.replace("$x$", "$q$");
    let (script, reused) = session.compile(edited.into(), |_| {}).unwrap();
    assert!(reused);
    assert_eq!(run(script), expected.replace("<mi>x</mi>", "<mi>q</mi>"));
    let invalid = source.replace(r#"\ping("hole")"#, r"\missing");
    assert!(session.compile(invalid.into(), |_| {}).is_err());
}
