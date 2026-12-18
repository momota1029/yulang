//! One source tail per entry script. The root reader yields a handle;
//! only instantiating Render traverses the suspended block document.
use super::*;

pub(super) struct Reader {
    pub get: usize,
    pub role: Node,
    pub doc: Node,
    pub position: usize,
    pub parameters: Option<document::Parameters>,
    // Only the parsed, hole-free literal is shared across draws. A session
    // already has this evidence in its private formula input slots.
    pub(super) literals: HashMap<Node, Arc<str>>,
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
            literals: HashMap::new(),
            drawing: false,
            parameters: None,
        });
        Ok(())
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
            let expr = one(&n, K::OperatorChain)?;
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
            && reader.drawing
            && reader.parameters.is_none()
        {
            reader.literals.insert(n.clone(), value.clone());
        }
        Expr::Literal(Value::Text(value))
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

#[cfg(test)]
thread_local! {
    static CLOSED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[test]
fn only_whole_constant_formulas_discharge_the_lexical_check() {
    let template = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/yumark_math.yu"
    ));
    let header = template
        .split_once("say \"<!")
        .unwrap()
        .0
        .replace("tag:int", "site:str");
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
