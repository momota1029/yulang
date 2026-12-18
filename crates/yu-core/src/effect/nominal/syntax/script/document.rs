//! Incremental entry for one manuscript. The compiled prefix takes private
//! string inputs. Only the document plan can assign these positions. A new
//! plan must agree on every call, binding and argument kind to reuse code.
use super::super::{
    modules,
    surface::Surface,
    yumark::{self, Leaf, Plan, RunPlan, math},
};
use super::*;
use std::path::{Path, PathBuf};

/// One file, one standard prelude and one instrumented rendering format.
/// A successful build returns the checked program and whether code was
/// reused. Execute the program anew with that revision's arguments.
pub struct ManuscriptSession {
    file: PathBuf,
    site: (&'static str, &'static str),
    cached: Option<Compiled>,
}

struct Compiled {
    script: Script,
    key: Option<Key>,
    first: usize,
}

impl ManuscriptSession {
    pub fn new(file: &Path, format: &'static str, field: &'static str) -> Self {
        Self {
            file: file.into(),
            site: (format, field),
            cached: None,
        }
    }

    pub fn compile(
        &mut self,
        text: Arc<str>,
        literal: impl FnMut(&str),
    ) -> Result<(&Script, bool), Diagnostic> {
        let mut lib = Prelude::standard()?.clone();
        lib.render_site = Some(self.site);
        let surface = lib.surface(text.clone())?;
        render::math_literals(&surface.root, literal);
        let mut inputs = Inputs::default();
        let mut key = Key::extract(&surface, &text, &mut inputs);
        let reused = key.is_some()
            && self.cached.as_mut().is_some_and(|old| {
                old.key == key
                    && old.script.words.is_none()
                    && old.script.code.rebind_text(old.first, &inputs.values)
            });
        if !reused {
            let track = key.is_some().then_some(Reuse::Document(&mut inputs));
            let result =
                lib.compile_reporting(surface.clone(), Some(&self.file), false, None, None, track);
            let script = match result {
                Ok(image) => image,
                // Some specialized expressions demand a literal. Keep the
                // ordinary compiler authoritative, including for diagnostics.
                Err(_) if key.is_some() => {
                    key = None;
                    lib.compile_reporting(surface, Some(&self.file), false, None, None, None)?
                }
                Err(e) => return Err(e),
            };
            // A native diagnostic stores the original source tree. It
            // remains valid in the fixed prefix, not in an edited tail.
            if key.as_ref().is_some_and(|k| {
                script
                    .host_sites
                    .values()
                    .any(|pos| !pos.within_prefix(k.prefix.len()))
            }) {
                key = None;
            }
            self.cached = Some(Compiled {
                script,
                key,
                first: inputs.first,
            });
        }
        Ok((&self.cached.as_ref().unwrap().script, reused))
    }
}

#[derive(PartialEq)]
struct Key {
    prefix: String,
    // Surface projection can load modules based on individual tokens.
    flags: [bool; 10],
    steps: Vec<Shape>,
}

#[derive(PartialEq)]
enum Shape {
    Define(usize, rowan::GreenNode),
    Run(&'static str, bool, usize),
    Text,
    Formula(K),
    Expression(Option<usize>, rowan::GreenNode),
}

impl Key {
    fn extract(surface: &Surface, source: &str, inputs: &mut Inputs) -> Option<Self> {
        let root = &surface.root;
        let doc = root.last_child().filter(|n| n.kind() == K::Manuscript)?;
        // A linked file can change without any change to the entry source.
        if root.children().any(modules::needs_link) {
            return None;
        }
        let mut key = Self {
            prefix: source
                .get(..usize::from(doc.text_range().start()))?
                .to_owned(),
            flags: [
                surface.handlers,
                surface.flow,
                surface.args,
                surface.time,
                surface.files,
                surface.net,
                surface.config,
                surface.testing,
                surface.math,
                surface.math_type,
            ],
            steps: Vec::new(),
        };
        match yumark::plan(&doc).ok()? {
            Plan::Single(run) => key.run(run, inputs),
            Plan::Blocks(ps) => {
                for p in ps {
                    key.run(p.into(), inputs);
                }
            }
            Plan::Scoped(steps) => {
                for step in steps {
                    match step {
                        yumark::Step::Define(n) => key.steps.push(Shape::Define(
                            n.text_range().start().into(),
                            n.green().into_owned(),
                        )),
                        yumark::Step::Draw(p) => key.run(p.into(), inputs),
                    }
                }
            }
        }
        // Slots are addressed by their origin on a miss and by order on
        // a hit. If any origins alias, use the ordinary compiler instead.
        (inputs.params.0.len() == inputs.values.len()).then_some(key)
    }

    fn run(&mut self, run: RunPlan, inputs: &mut Inputs) {
        self.steps
            .push(Shape::Run(run.method, run.paragraph, run.leaves.len()));
        for leaf in run.leaves {
            let (kind, range) = site(&leaf);
            let start = range.start;
            inputs.add(Place::Site(start), marker(kind, range));
            match leaf {
                Leaf::Text { value, .. } => {
                    self.steps.push(Shape::Text);
                    inputs.add(Place::Text(start), value);
                }
                Leaf::Embedded(n) => {
                    if let Some((expr, value)) = constant_formula(&n) {
                        self.steps.push(Shape::Formula(expr.kind()));
                        inputs.add(Place::Formula(expr), value);
                    } else {
                        // Top-level site arguments relocate with the leaf.
                        // Nested quotes also have sites of their own.
                        let fixed = n.descendants().any(|n| n.kind() == K::YmDoc);
                        self.steps.push(Shape::Expression(
                            fixed.then_some(start),
                            n.green().into_owned(),
                        ));
                    }
                }
            }
        }
    }
}

fn constant_formula(n: &Node) -> Option<(Node, String)> {
    let chain = one(n, K::OperatorChain).ok()?;
    let mut children = chain.children();
    let expr = children.next()?;
    if children.next().is_some()
        || !matches!(
            expr.kind(),
            K::InlineMathExpression | K::BlockMathExpression
        )
    {
        return None;
    }
    let mut parts = math::plan(&expr).ok()?.into_iter();
    let math::Part::Text(value) = parts.next()? else {
        return None;
    };
    parts.next().is_none().then_some((expr, value))
}

fn site(leaf: &Leaf) -> (&'static str, std::ops::Range<usize>) {
    match leaf {
        Leaf::Text { span, .. } => ("text", span.clone()),
        Leaf::Embedded(node) => ("embed", node.text_range().into()),
    }
}

fn marker(kind: &str, range: std::ops::Range<usize>) -> String {
    format!("{kind}:{}:{}", range.start, range.end)
}

#[derive(PartialEq, Eq, Hash)]
enum Place {
    Site(usize),
    Text(usize),
    Formula(Node),
}

#[derive(Default)]
pub(super) struct Inputs {
    params: Parameters,
    values: Vec<Arc<str>>,
    first: usize,
}

#[derive(Default)]
pub(super) struct Parameters(HashMap<Place, usize>);

impl Inputs {
    fn add(&mut self, key: Place, value: String) {
        self.params.0.insert(key, self.values.len());
        self.values.push(value.into());
    }

    pub(super) fn install(&mut self, d: &mut Driver<'_>) {
        self.first = d.cells.len();
        for value in &self.values {
            d.push(Expr::Literal(Value::Text(value.clone())), Event::Private);
        }
        for slot in self.params.0.values_mut() {
            *slot += self.first + 1;
        }
        d.effects.manuscript.as_mut().unwrap().parameters = Some(std::mem::take(&mut self.params));
    }
}

impl Driver<'_> {
    fn parameters(&self) -> Option<&Parameters> {
        self.effects.manuscript.as_ref()?.parameters.as_ref()
    }

    pub(super) fn document_formula(&self, expr: &Node) -> Option<Expr> {
        self.parameters()?
            .0
            .get(&Place::Formula(expr.clone()))
            .copied()
            .map(Expr::Read)
    }

    pub(super) fn document_text(&self, n: &Node, start: usize, value: &str) -> Expr {
        if n.kind() == K::Manuscript
            && let Some(slot) = self.parameters().and_then(|p| p.0.get(&Place::Text(start)))
        {
            return Expr::Read(*slot);
        }
        product::text(value)
    }

    pub(super) fn document_site(&self, n: &Node, leaf: &Leaf) -> Expr {
        let (kind, range) = site(leaf);
        if n.kind() == K::Manuscript
            && let Some(slot) = self
                .parameters()
                .and_then(|p| p.0.get(&Place::Site(range.start)))
        {
            return Expr::Read(*slot);
        }
        Expr::Literal(Value::Text(marker(kind, range).into()))
    }
}
