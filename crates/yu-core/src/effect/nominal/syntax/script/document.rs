//! Incremental entry for one manuscript. The compiled prefix takes private
//! string and paragraph inputs. Only the document plan can assign these
//! positions. All fixed calls, bindings and argument kinds must agree.
use super::super::{
    binders, checked_file, modules, scan_header, surface,
    surface::Surface,
    yumark::{self, Leaf, Plan, RunPlan, math},
};
use super::*;
use std::path::{Path, PathBuf};
mod formulas;
#[cfg(all(feature = "pdf", not(target_arch = "wasm32")))]
pub(super) mod panels;
pub(super) use formulas::{FormulaRuns, InlineBodies};
#[cfg(all(feature = "pdf", not(target_family = "wasm")))]
pub(super) mod print;
mod project;
mod prose;
mod rows;
use project::Project;
pub(super) use prose::Segments;

/// One entry file, one standard prelude and one instrumented rendering format.
/// A successful build returns the checked program and whether code was
/// reused. Execute the program anew with that revision's arguments.
pub struct ManuscriptSession {
    file: PathBuf,
    site: (&'static str, &'static str),
    cached: Option<Compiled>,
    prefix: Option<Prefix>,
    parsed: modules::ParsedFiles,
    project: Option<Project>,
}

// The root parser gives a final manuscript all remaining bytes. Keep the
// checked raw root (one revision) independently of the executable cache.
// Reproject after splicing, so offsets, imported modules and flags always
// reflect the new tree, even if the shape of the document has changed.
struct Prefix {
    file: yu_syntax::ParsedFile,
    start: usize,
    index: usize,
}

impl Prefix {
    fn new(file: yu_syntax::ParsedFile) -> Option<Self> {
        // An isolated tail sees only the prelude's operator table.
        if !file.header().operators().is_empty() {
            return None;
        }
        let root = Node::new_root(file.green().clone());
        let doc = root.last_child_or_token()?.into_node()?;
        if doc.kind() != K::Manuscript {
            return None;
        }
        Some(Self {
            file,
            start: doc.text_range().start().into(),
            index: doc.index(),
        })
    }

    fn replace(
        &self,
        lib: &Prelude,
        text: &str,
        header: &yu_syntax::HeaderInfo,
    ) -> Option<Surface> {
        u32::try_from(text.len()).ok()?;
        if header != self.file.header() {
            return None;
        }
        let tail = text.strip_prefix(&self.file.source()[..self.start])?;
        if !tail.starts_with("...") {
            return None;
        }
        let tail: Arc<str> = tail.into();
        let local = Arc::new(scan_header(tail.clone()));
        if !local.operators().is_empty() {
            return None;
        }
        // On any recovery, run the ordinary path for file-relative errors.
        let file = checked_file(tail, local, lib.syntax.clone()).ok()?;
        let mut children = file.green().children();
        let doc = children.next()?.into_node()?;
        if children.next().is_some() || doc.kind() != K::Manuscript.into() {
            return None;
        }
        let root = self
            .file
            .green()
            .replace_child(self.index, doc.to_owned().into());
        surface::project_root(&root, text).ok()
    }

    fn parse(
        cache: &mut Option<Self>,
        lib: &Prelude,
        text: Arc<str>,
        path: Option<&Path>,
        sources: Option<&modules::Sources>,
    ) -> Result<Surface, Diagnostic> {
        let header = Arc::new(scan_header(text.clone()));
        let surface =
            if let Some(surface) = cache.as_ref().and_then(|p| p.replace(lib, &text, &header)) {
                surface
            } else {
                let (file, infixes) = lib.script_syntax(text, path, sources, |_| {})?;
                super::super::validate(&file)?;
                let surface = modules::infix::project(&file, infixes)?;
                *cache = if surface.sites.infixes.has_imports() {
                    None
                } else {
                    Self::new(file)
                };
                surface
            };
        binders::exports(&surface.root)?;
        Ok(surface)
    }
}

struct Compiled {
    script: Script,
    key: Option<Key>,
    first: usize,
    prose_pc: usize,
}

impl ManuscriptSession {
    pub fn new(file: &Path, format: &'static str, field: &'static str) -> Self {
        Self {
            file: file.into(),
            site: (format, field),
            cached: None,
            prefix: None,
            parsed: Default::default(),
            project: None,
        }
    }

    /// A failed check can leave an older image here. Only the editor
    /// owning the session can attest that its accepted revision is current.
    #[cfg(all(feature = "pdf", not(target_arch = "wasm32")))]
    pub(crate) fn last_compiled(&self) -> Option<&Script> {
        Some(&self.cached.as_ref()?.script)
    }

    /// Borrow the original checked image only while the revision is current.
    #[cfg(all(feature = "pdf", not(target_arch = "wasm32")))]
    pub(crate) fn evaluate_frozen<'a>(
        &'a self,
        boxes: &'a FrozenBoxes,
    ) -> Option<impl crate::typeset::deferred::Evaluate + 'a> {
        boxes.bind(self.last_compiled()?)
    }

    pub fn compile(
        &mut self,
        text: Arc<str>,
        literal: impl FnMut(&str),
    ) -> Result<(&Script, bool), Diagnostic> {
        self.compile_from(text, None, literal)
    }

    /// Resolve all user modules against a single in-memory revision, with
    /// the same path candidates as compile(). Never fall back to disk.
    pub fn compile_with_sources(
        &mut self,
        text: Arc<str>,
        sources: &HashMap<PathBuf, Arc<str>>,
        literal: impl FnMut(&str),
    ) -> Result<(&Script, bool), Diagnostic> {
        self.compile_from(text, Some(sources), literal)
    }

    /// Compile a read-only publication, retaining just the checked
    /// program. No later edit can rebind its source slots. Resolve
    /// user modules only within the supplied in-memory revision.
    pub fn compile_immutable(
        mut self,
        text: Arc<str>,
        sources: &HashMap<PathBuf, Arc<str>>,
    ) -> Result<Script, Diagnostic> {
        self.compile_with_sources(text, sources, |_| {})?;
        Ok(self
            .cached
            .expect("a successful compile installed its script")
            .script)
    }

    /// Keep the checked program and its input key, leaving the interactive
    /// parser to open the actual project on the first request.
    #[cfg(feature = "preview-cache")]
    pub fn discard_syntax_cache(&mut self) {
        self.project = None;
        self.prefix = None;
        self.parsed = Default::default();
    }

    fn compile_from(
        &mut self,
        text: Arc<str>,
        sources: Option<&modules::Sources>,
        mut literal: impl FnMut(&str),
    ) -> Result<(&Script, bool), Diagnostic> {
        // Even an in-place rebind changes the meaning of captured slots.
        // Revoke before parsing so a failed edit cannot revive the old run.
        #[cfg(all(feature = "pdf", not(target_arch = "wasm32")))]
        if let Some(old) = &mut self.cached {
            old.script.frozen_revision.take();
        }
        let mut lib = Prelude::standard()?.clone();
        lib.render_site = Some(self.site);
        let surface = Prefix::parse(
            &mut self.prefix,
            &lib,
            text.clone(),
            Some(&self.file),
            sources,
        )?;
        if let (Some(project), Some(old), Some(files)) = (&self.project, &mut self.cached, sources)
            && project
                .rebind(
                    old,
                    &lib,
                    files,
                    &surface,
                    &text,
                    &mut self.parsed,
                    &mut literal,
                )
                .is_some()
        {
            return Ok((&self.cached.as_ref().unwrap().script, true));
        }
        // The parser cache can now describe a partially linked revision.
        self.project = None;
        let link = lib.link_script(
            &surface,
            Some(&self.file),
            false,
            sources,
            Some(&mut self.parsed),
        )?;
        render::math_literals(&surface.root, link.as_ref(), literal);
        let mut inputs = Inputs::default();
        let mut key = Key::extract(&surface, &text, link.as_ref(), &mut inputs);
        // Rebinding a closed set replays ordinary child files in isolation.
        // A realm/ route also depends on the original entry's root.
        let project = if link.as_ref().is_some_and(|l| !l.uses_band_routes()) && key.is_some() {
            sources.and_then(|files| Project::remember(files, &surface, &self.parsed))
        } else {
            None
        };
        let reused = key.is_some()
            && self
                .cached
                .as_mut()
                .is_some_and(|old| old.key == key && old.rebind(&inputs));
        if reused {
            if let Some(link) = &link {
                let script = &mut self.cached.as_mut().unwrap().script;
                script.render_sources.clear();
                script
                    .render_sources
                    .extend(link.sources.iter().map(|(_, file)| file.clone()));
            }
        } else {
            let track = key.is_some().then_some(Reuse::Document(&mut inputs));
            let result = lib.compile_linked(
                surface.clone(),
                &link,
                Entry::new(Some(&self.file), Some(&text)),
                false,
                None,
                None,
                track,
            );
            let mut script = match result {
                Ok(image) => image,
                // Some specialized expressions demand a literal. Keep the
                // ordinary compiler authoritative, including for diagnostics.
                Err(_) if key.is_some() => {
                    key = None;
                    lib.compile_linked(
                        surface,
                        &link,
                        Entry::new(Some(&self.file), Some(&text)),
                        false,
                        None,
                        None,
                        None,
                    )?
                }
                Err(e) => return Err(e),
            };
            // A native diagnostic stores the original source tree. It
            // remains valid in the fixed prefix, not in an edited tail.
            if key.is_some()
                && script
                    .host_sites
                    .values()
                    .any(host::Location::in_manuscript)
            {
                key = None;
            }
            if key.is_some() && script.words.is_none() {
                // The bundled formula worker depends only on the measured
                // font table and its request, not on the compiled article.
                // Keep only these completed drawings across a new image.
                let mut memo = SessionMemo::default();
                if let Some(old) = self.cached.as_mut().and_then(|c| c.script.memo.as_mut()) {
                    memo.shapes = std::mem::take(&mut old.get_mut().shapes);
                }
                script.memo = Some(Box::new(std::cell::RefCell::new(memo)));
            }
            self.cached = Some(Compiled {
                script,
                key,
                first: inputs.first,
                prose_pc: inputs.prose_pc,
            });
        }
        self.project = project;
        Ok((&self.cached.as_ref().unwrap().script, reused))
    }
}

#[derive(PartialEq)]
struct Key {
    entry: FilePlan,
    // Surface projection can load modules based on individual tokens.
    flags: Flags,
    dependencies: Option<Box<Dependencies>>,
}

#[derive(PartialEq)]
struct Dependencies {
    files: Vec<(PathBuf, FilePlan)>,
    args: bool,
    float_rows: bool,
    hdf5: bool,
    read_stream: bool,
    math: bool,
    libraries: std::collections::BTreeSet<&'static str>,
}

#[derive(PartialEq)]
struct FilePlan {
    prefix: String,
    steps: Vec<Shape>,
}

#[derive(PartialEq)]
enum Shape {
    Define(usize, rowan::GreenNode),
    Run(&'static str, bool, usize),
    Text,
    // Multi-block only. Every fixed run adds one more text gap. A
    // single block bypasses the collection dictionary and cannot match.
    Prose,
    Paper { heading: bool },
    Formula(K),
    Expression(Option<usize>, rowan::GreenNode),
    Quote(rowan::GreenNode, Box<[u32]>),
    EndQuote,
}

type Flags = [bool; 13];

impl Key {
    fn flags(surface: &Surface) -> Flags {
        Self::features(surface, false)
    }

    fn features(surface: &Surface, paper: bool) -> Flags {
        [
            surface.handlers,
            surface.flow,
            surface.args,
            surface.float_rows,
            surface.hdf5,
            surface.read_stream,
            surface.time,
            surface.files,
            surface.net,
            surface.config,
            surface.testing,
            // Both revisions already link the math implementation for a
            // paper window. All non-row expressions remain in the key.
            surface.math || paper,
            surface.math_type,
        ]
    }

    fn extract(
        surface: &Surface,
        source: &str,
        link: Option<&modules::Link>,
        inputs: &mut Inputs,
    ) -> Option<Self> {
        surface
            .root
            .last_child()
            .filter(|n| n.kind() == K::Manuscript)?;
        let entry = FilePlan::read(&surface.root, source, 0, inputs)?;
        let dependencies = if let Some(link) = link {
            // Resolve paths on every request, including ambiguous or missing
            // alternatives. A repeated embed shares one file's inputs.
            let mut files = Vec::with_capacity(link.sources.len());
            for (id, (root, file)) in link.sources.iter().enumerate() {
                let plan = FilePlan::read(root, file.text(), id + 1, inputs)?;
                files.push((file.to_path_buf(), plan));
            }
            Some(Box::new(Dependencies {
                files,
                args: link.args,
                float_rows: link.float_rows,
                hdf5: link.hdf5,
                read_stream: link.read_stream,
                math: link.math,
                libraries: link.libraries.clone(),
            }))
        } else {
            None
        };
        // Slots are addressed by their origin on a miss and by order on
        // a hit. If any origins alias, use the ordinary compiler instead.
        (inputs.params.scalars.len() == inputs.values.len()).then_some(Self {
            entry,
            flags: Self::features(surface, inputs.prose.paper),
            dependencies,
        })
    }
}

impl FilePlan {
    fn read(root: &Node, source: &str, file: usize, inputs: &mut Inputs) -> Option<Self> {
        let Some(doc) = root.last_child().filter(|n| n.kind() == K::Manuscript) else {
            return Some(Self {
                prefix: source.to_owned(),
                steps: Vec::new(),
            });
        };
        let mut key = Self {
            prefix: source
                .get(..usize::from(doc.text_range().start()))?
                .to_owned(),
            steps: Vec::new(),
        };
        key.document(&doc, file, yumark::plan(&doc).ok()?, inputs);
        Some(key)
    }

    fn document(&mut self, doc: &Node, file: usize, plan: Plan, inputs: &mut Inputs) {
        match plan {
            Plan::Single(run) => self.run(doc, file, run, inputs),
            Plan::Blocks(mut ps) => {
                if doc.kind() == K::Manuscript && ps.len() >= 2 {
                    let heading = inputs.prose.collect(doc, file, &mut ps);
                    self.steps.push(if inputs.prose.paper {
                        Shape::Paper { heading }
                    } else {
                        Shape::Prose
                    });
                }
                for p in ps {
                    self.run(doc, file, p.into(), inputs);
                }
            }
            Plan::Scoped(steps) => {
                for step in steps {
                    match step {
                        yumark::Step::Define(n) => self.steps.push(Shape::Define(
                            n.text_range().start().into(),
                            n.green().into_owned(),
                        )),
                        yumark::Step::Draw(p) => self.run(doc, file, p.into(), inputs),
                    }
                }
            }
        }
    }

    fn run(&mut self, doc: &Node, file: usize, run: RunPlan, inputs: &mut Inputs) {
        self.steps
            .push(Shape::Run(run.method, run.paragraph, run.leaves.len()));
        for leaf in run.leaves {
            let (kind, range) = site(&leaf);
            let start = range.start;
            inputs.add(Place::Site(doc.clone(), start), marker(file, kind, range));
            match leaf {
                Leaf::Text { value, .. } => {
                    self.steps.push(Shape::Text);
                    inputs.add(Place::Text(doc.clone(), start), value);
                }
                Leaf::Embedded(n) => {
                    if let Some((expr, value)) = constant_formula(&n) {
                        self.steps.push(Shape::Formula(expr.kind()));
                        inputs.add(Place::Formula(expr), value);
                    } else if let Some((shape, arguments)) = expression(&n) {
                        self.steps.push(shape);
                        for (quote, plan) in arguments {
                            self.document(&quote, file, plan, inputs);
                            self.steps.push(Shape::EndQuote);
                        }
                    } else {
                        // A quote we cannot plan may have embedded sites whose
                        // absolute positions would otherwise become stale.
                        self.steps
                            .push(Shape::Expression(Some(start), n.green().into_owned()));
                    }
                }
            }
        }
    }
}

// Split off the outer document arguments in source order. Keep their
// delimiters, the callee and every other argument in one exact syntax key.
// Nested calls belong to the individual document plans. Validate all of
// them before assigning any input slots to this expression.
fn expression(n: &Node) -> Option<(Shape, Vec<(Node, Plan)>)> {
    use rowan::{GreenNode, WalkEvent};
    let mut walk = n.preorder();
    let mut arguments = Vec::new();
    let mut fields = Vec::new();
    let mut edits: Vec<(Node, GreenNode)> = Vec::new();
    while let Some(event) = walk.next() {
        match event {
            WalkEvent::Enter(quote)
                if matches!(
                    quote.kind(),
                    K::InlineDocumentExpression | K::BlockDocumentExpression
                ) =>
            {
                walk.skip_subtree();
                let body = one(&quote, K::YmDoc).ok()?;
                let plan = yumark::plan(&quote).ok()?;
                edits.push((body, GreenNode::new(K::YmDoc.into(), std::iter::empty())));
                arguments.push((quote, plan));
            }
            WalkEvent::Enter(node) if !arguments.is_empty() && node.kind() == K::AssignmentTail => {
                // Named fields after a variable-length quote can move within
                // the same call. Panel edits rely on their relative offsets.
                fields.push(u32::from(
                    node.text_range().start() - n.text_range().start(),
                ));
            }
            WalkEvent::Leave(parent) if !edits.is_empty() => {
                // Completed children form a suffix. Replace all siblings at
                // once so that each common ancestor is rebuilt only once.
                let mut first = edits.len();
                while first > 0 && edits[first - 1].0.parent().as_ref() == Some(&parent) {
                    first -= 1;
                }
                if first == edits.len() {
                    continue;
                }
                let key = {
                    let mut changes = edits.drain(first..).peekable();
                    let green = parent.green();
                    let children =
                        green.children().enumerate().map(|(index, child)| {
                            match changes.next_if(|(node, _)| node.index() == index) {
                                Some((_, key)) => key.into(),
                                None => child.to_owned(),
                            }
                        });
                    GreenNode::new(green.kind(), children)
                };
                edits.push((parent, key));
            }
            _ => {}
        }
    }
    let shape = match edits.pop() {
        None => Shape::Expression(None, n.green().into_owned()),
        Some((root, key)) if root == *n && edits.is_empty() => {
            Shape::Quote(key, fields.into_boxed_slice())
        }
        _ => return None,
    };
    Some((shape, arguments))
}

fn constant_formula(n: &Node) -> Option<(Node, String)> {
    let chain = one(n, K::OperatorChain).ok()?;
    let expr = single_formula(&chain)?;
    let mut parts = math::plan(&expr).ok()?.into_iter();
    let math::Part::Text(value) = parts.next()? else {
        return None;
    };
    parts.next().is_none().then_some((expr, value))
}

pub(super) fn single_formula(chain: &Node) -> Option<Node> {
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
    Some(expr)
}

fn site(leaf: &Leaf) -> (&'static str, std::ops::Range<usize>) {
    match leaf {
        Leaf::Text { span, .. } => ("text", span.clone()),
        Leaf::Embedded(node) => ("embed", node.text_range().into()),
    }
}

fn marker(file: usize, kind: &str, range: std::ops::Range<usize>) -> String {
    if file == 0 {
        format!("{kind}:{}:{}", range.start, range.end)
    } else {
        format!("{kind}:{}:{}:{file}", range.start, range.end)
    }
}

#[derive(PartialEq, Eq, Hash)]
enum Place {
    // Match only the quote in this compilation, never an unrelated
    // library or sibling document at the same byte offset.
    Site(Node, usize),
    Text(Node, usize),
    Formula(Node),
}

#[derive(Default)]
pub(super) struct Inputs {
    params: Parameters,
    values: Vec<Arc<str>>,
    first: usize,
    prose_pc: usize,
    prose: prose::Columns,
}

#[derive(Default)]
pub(super) struct Parameters {
    scalars: HashMap<Place, usize>,
    paragraphs: HashMap<Node, Segments>,
}

impl Inputs {
    fn add(&mut self, key: Place, value: String) {
        self.params.scalars.insert(key, self.values.len());
        self.values.push(value.into());
    }

    pub(super) fn install(&mut self, d: &mut Driver<'_>) {
        self.first = d.cells.len();
        for value in &self.values {
            d.push(Expr::Literal(Value::Text(value.clone())), Event::Private);
        }
        for slot in self.params.scalars.values_mut() {
            *slot += self.first + 1;
        }
        self.prose_pc = d.steps.len();
        self.prose.install(d, &mut self.params);
        d.effects.manuscript.as_mut().unwrap().parameters = Some(std::mem::take(&mut self.params));
    }
}

impl Driver<'_> {
    // A local namesake cannot supply the standard text, paragraph, math
    // and join implementations. Require the instrumented field to come
    // from the linked standard library too.
    pub(super) fn bundled_paper(&self, owner: Option<&str>) -> bool {
        let (Some(("paper", "site")), Some(link), Some("paper")) =
            (self.lib.render_site, self.link, owner)
        else {
            return false;
        };
        self.shapes
            .get("paper")
            .and_then(|s| s.types.get("site"))
            .is_some_and(|site| link.in_typeset(site))
    }

    fn parameters(&self) -> Option<&Parameters> {
        self.effects.manuscript.as_ref()?.parameters.as_ref()
    }

    pub(super) fn document_formula(&self, expr: &Node) -> Option<Expr> {
        let reader = self.effects.manuscript.as_ref()?;
        let Some(params) = &reader.parameters else {
            return reader
                .literals
                .get(expr)
                .cloned()
                .map(|s| Expr::Literal(Value::Text(s)));
        };
        params
            .scalars
            .get(&Place::Formula(expr.clone()))
            .copied()
            .map(Expr::Read)
    }

    pub(super) fn document_text(&self, n: &Node, start: usize, value: &str) -> Expr {
        if let Some(params) = self.parameters()
            && let Some(slot) = params.scalars.get(&Place::Text(n.clone(), start))
        {
            return Expr::Read(*slot);
        }
        product::text(value)
    }

    pub(super) fn document_site(&self, n: &Node, leaf: &Leaf) -> Expr {
        let (kind, range) = site(leaf);
        if let Some(slot) = self
            .parameters()
            .and_then(|p| p.scalars.get(&Place::Site(n.clone(), range.start)))
        {
            return Expr::Read(*slot);
        }
        let file = self.link.map_or(0, |l| l.source_id(n));
        Expr::Literal(Value::Text(marker(file, kind, range).into()))
    }
}

#[test]
fn only_identical_child_revisions_share_syntax_at_the_same_mount() {
    let mut session = ManuscriptSession::new(Path::new("main.yu"), "html", "site");
    let root: Arc<str> = "use std::yumark::format::*\nuse std::yumark::html::*\n\
        say ((html {tag:0,}).render (manuscript::get()))\n...\n\\embed mod a\n\\embed mod b"
        .into();
    let mut files = modules::Sources::new();
    let chapter = |text: &str| Arc::<str>::from(format!("emit (manuscript::get())\n...\n{text}"));
    files.insert("a.yu".into(), chapter("甲"));
    files.insert("b.yu".into(), chapter("乙"));
    let mut read = |files: &modules::Sources| {
        session
            .compile_with_sources(root.clone(), files, |_| {})
            .unwrap();
        session.parsed.roots()
    };
    let first = read(&files);
    files.insert("a.yu".into(), chapter("甲"));
    files.insert("b.yu".into(), chapter("丙"));
    let second = read(&files);
    assert_eq!(first[0], second[0]);
    assert_ne!(first[1], second[1]);
    files.remove(Path::new("a.yu"));
    files.insert("a/mod.yu".into(), chapter("甲"));
    let third = read(&files);
    assert_ne!(second[0], third[0]);
    assert_eq!(second[1], third[1]);
}

#[test]
fn reparsing_a_manuscript_preserves_the_full_surface() {
    let lib = Prelude::standard().unwrap();
    let mut cache = None;
    let prefix = "my title = \"原稿\"\r\nmy price x = x + 1\r\n... \t\r\n";
    let text: Arc<str> = format!("{prefix}ここに本文").into();
    Prefix::parse(&mut cache, lib, text, None, None).unwrap();
    let original = cache.as_ref().unwrap().file.green().clone();
    for body in [
        "",
        "前$x^2$後\r\n\r\n$$y+1$$\r\n",
        "##:name 見出し\n\\title; は \\price(3) 円\n...\n",
        "\\my tmp = args::get();\n\\tmp;\n",
        "変更した本文",
    ] {
        let text: Arc<str> = format!("{prefix}{body}").into();
        let got = Prefix::parse(&mut cache, lib, text.clone(), None, None).unwrap();
        let expected = lib.surface(text).unwrap();
        assert_eq!(got.root.green(), expected.root.green());
        assert_eq!(Key::flags(&got), Key::flags(&expected));
        assert!(std::ptr::eq(
            &*original,
            &**cache.as_ref().unwrap().file.green()
        ));
    }
    for change in [
        format!("{prefix}未完の数式 $x"),
        format!("{prefix}直った"),
        "my title = 2\n...\n別の冒頭".into(),
        "my title = 2\nmy rest = 3".into(),
    ] {
        let text: Arc<str> = change.into();
        let got = Prefix::parse(&mut cache, lib, text.clone(), None, None);
        let expected = lib.surface(text);
        assert_eq!(
            got.map(|s| s.root.green().into_owned()),
            expected.map(|s| s.root.green().into_owned())
        );
    }
}
#[test]
fn rebinding_preserves_only_exact_text_answers_and_repeats_output() {
    let prefix = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/yumark_sites.yu"
    ))
    .replace(
        "f.render_inline s = escape s",
        "f.render_inline s = s.len.show",
    );
    let mut session = ManuscriptSession::new(Path::new("paper.yu"), "html", "site");
    for (i, (body, count, hits)) in [
        ("e\u{301}", 1, 0),
        ("e\u{301}", 1, 1),
        ("ab", 2, 1),
        ("ab", 2, 2),
    ]
    .into_iter()
    .enumerate()
    {
        let text = format!(
            "{prefix}\nsay \"tick\"\nsay ((html {{site:\"\",}}).render (manuscript::get()))\n...\n{body}"
        );
        let (script, reused) = session.compile(text.into(), |_| {}).unwrap();
        assert_eq!(reused, i > 0);
        let mut bytes = vec![];
        script.run(&mut bytes, 256).unwrap();
        assert_eq!(
            String::from_utf8(bytes).unwrap(),
            format!("tick\n<p>{count}</p>\n")
        );
        assert_eq!(
            script.memo.as_ref().unwrap().borrow().vm.primitives.hits,
            hits
        );
    }
}

#[test]
fn list_reuse_preserves_arguments_shots_output_and_abort_across_edits() {
    let header = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/yumark_sites.yu"
    ));
    let mut session = ManuscriptSession::new(Path::new("paper.yu"), "html", "site");
    let prefix = format!(
        r#"{header}
act flip:
    our coin: () -> bool
my both (a:[flip] _) = catch a:
    flip::coin(), k -> both (k true) + both (k false)
    v -> [v]
my page = (html {{site:"",}}).render (manuscript::get())
my arg = args::get()[0]
my visits = both {{
    my (a,b,c,d) = if flip::coin(): (page,arg,"A","B") else: (arg,page,"C","D")
    say a
    ([a] + [b])[1] + c + d
}}
say visits
if arg == "stop": builtin::abort page
visits
...
"#
    );
    let paragraph = "段落".repeat(160);
    let changed = format!("{paragraph}後");
    for (i, (body, arg)) in [
        ("前", "one"),
        (&paragraph, "one"),
        (&paragraph, "stop"),
        (&changed, "two"),
        ("前", "one"),
        ("前", "two"),
        ("後", "stop"),
        ("後", "two"),
        ("前", "one"),
    ]
    .into_iter()
    .enumerate()
    {
        let (script, reused) = session
            .compile(format!("{prefix}{body}").into(), |_| {})
            .unwrap();
        assert_eq!(reused, i != 0);
        let execute = || {
            let mut out = Vec::new();
            let result = script.run_with_args(&mut out, 256, Host::Native, &[arg.into()]);
            (String::from_utf8(out).unwrap(), result)
        };
        let memo = script.memo.as_ref().unwrap();
        // As in reentrant execution, use the exact same image with no memo.
        let baseline = {
            let _busy = memo.borrow_mut();
            execute()
        };
        let (output, result) = execute();
        assert_eq!(output, baseline.0);
        let page = format!("<p>{body}</p>");
        let paths = format!(r#"["{arg}AB", "{page}CD"]"#);
        assert_eq!(output, format!("{page}\n{arg}\n[{arg}AB, {page}CD]\n"));
        if arg == "stop" {
            for r in [result, baseline.1] {
                assert!(matches!(r, Err(RunError::Abort(msg)) if &*msg == page));
            }
        } else {
            let roots = result.unwrap();
            assert_eq!(roots, baseline.1.unwrap());
            assert_eq!(roots.last(), Some(&paths));
        }
        assert!(
            script
                .steps
                .read()
                .iter()
                .any(|s| matches!(s, Step::Select(_)))
        );
    }
}

#[test]
fn a_single_list_cell_survives_only_exact_arguments_and_the_same_image() {
    let mut session = ManuscriptSession::new(Path::new("paper.yu"), "html", "site");
    for (header, arg, reused, hits) in [
        ("", "x", false, 0),
        ("", "x", true, 1),
        ("", "y", true, 1),
        ("", "y", true, 2),
        ("// changed\n", "y", false, 0),
    ] {
        let text = format!("{header}say [args::get()[0]]\n...\nbody");
        let (script, hit) = session.compile(text.into(), |_| {}).unwrap();
        assert_eq!(hit, reused);
        let mut out = Vec::new();
        script
            .run_with_args(&mut out, 256, Host::Native, &[arg.into()])
            .unwrap();
        assert_eq!(String::from_utf8(out).unwrap(), format!("[{arg}]\n"));
        assert_eq!(script.memo.as_ref().unwrap().borrow().vm.lists.hits, hits);
    }
}

#[test]
fn reusing_a_flat_column_preserves_this_runs_row_boundaries_and_effects() {
    let mut session = ManuscriptSession::new(Path::new("paper.yu"), "html", "site");
    let src: Arc<str> = r#"my x = args::get()[0]
my split = x == "left"
my a = if split: [1,2] else: [1]
my b = if split: [3] else: [2,3]
my rows = [a, b, [4]]
say x
rows[0]
rows[1]
rows[2]
...
本文"#
        .into();
    for (arg, expected, hits) in [
        ("left", ["[1, 2]", "[3]", "[4]"], 0),
        ("right", ["[1]", "[2, 3]", "[4]"], 1),
        ("left", ["[1, 2]", "[3]", "[4]"], 1),
    ] {
        let (script, _) = session.compile(src.clone(), |_| {}).unwrap();
        let mut out = Vec::new();
        let roots = script
            .run_with_args(&mut out, 256, Host::Native, &[arg.into()])
            .unwrap();
        assert_eq!(String::from_utf8(out).unwrap(), format!("{arg}\n"));
        assert_eq!(&roots[roots.len() - 3..], expected);
        assert_eq!(script.reused_columns(), hits);
    }
}

#[test]
fn packed_and_extracted_rows_use_the_current_arguments_across_revisions() {
    let mut session = ManuscriptSession::new(Path::new("paper.yu"), "html", "site");
    let prefix = r#"my x = args::get()[0]
my rows = [["頭",x,"尾"],[x,"中",x]]
say rows[0]
say rows[1]
rows[0]
rows[1]
...
"#;
    for (i, arg) in ["前", "前", "後", "前"].into_iter().enumerate() {
        let (script, reused) = session
            .compile(format!("{prefix}本文{i}").into(), |_| {})
            .unwrap();
        assert_eq!(reused, i != 0);
        let execute = || {
            let mut out = Vec::new();
            let roots = script
                .run_with_args(&mut out, 256, Host::Native, &[arg.into()])
                .unwrap();
            (String::from_utf8(out).unwrap(), roots)
        };
        let expected = {
            let _busy = script.memo.as_ref().unwrap().borrow_mut();
            execute()
        };
        assert_eq!(execute(), expected);
        let (_, roots) = expected;
        assert_eq!(
            &roots[roots.len() - 2..],
            [
                format!(r#"["頭", "{arg}", "尾"]"#),
                format!(r#"["{arg}", "中", "{arg}"]"#)
            ]
        );
    }
}

#[test]
fn metric_reuse_survives_math_text_changes_but_rechecks_every_field() {
    let mut session = ManuscriptSession::new(Path::new("paper.yu"), "paper", "site");
    let header = r#"use std::mark::format::*
use std::mark::typeset::*
say "ready"
...
"#;
    let mut fields = vec!["0".to_owned(); 1546];
    fields[18] = "34".into();
    fields[19] = fields.len().to_string();
    for (i, (text, last, hits)) in [
        ("", "1", 0),
        ("", "1", 1),
        ("0:前<0 12 8 2", "1", 2),
        ("0:後<0 13 9 2", "1", 3),
        ("", "2", 3),
        ("", "３", 3),
        ("", "2", 3),
        ("", "2", 4),
    ]
    .into_iter()
    .enumerate()
    {
        let (script, reused) = session
            .compile(format!("{header}本文{i}").into(), |_| {})
            .unwrap();
        assert_eq!(reused, i != 0);
        let mut args = vec!["--flow".to_string()];
        if !text.is_empty() {
            args.extend(["--mtext".into(), text.into()]);
        }
        args.push(String::new());
        *fields.last_mut().unwrap() = last.to_owned();
        args.extend_from_slice(&fields);
        let run = || {
            let mut log = Vec::new();
            let result = script
                .run_with_args(&mut log, 512, Host::Native, &args)
                .map_err(|err| match err {
                    RunError::Abort(msg) => msg,
                    other => panic!("{other:?}"),
                });
            (log, result)
        };
        let memo = script.memo.as_ref().unwrap();
        let expected = {
            let _busy = memo.borrow_mut();
            run()
        };
        let actual = run();
        assert_eq!(actual, expected);
        if last == "３" {
            assert_eq!(&*actual.1.unwrap_err(), "invalid metric");
        } else {
            actual.1.unwrap();
            assert_eq!(actual.0, b"ready\n");
        }
        assert_eq!(memo.borrow().vm.primitives.decimal_hits, hits);
    }
}

#[cfg(all(test, feature = "pdf", not(target_arch = "wasm32")))]
#[test]
fn frozen_boxes_follow_layout_inputs_only_until_the_next_compile() {
    use crate::typeset::deferred::{Answer, Evaluate, Query};

    let source = r#"use std::mark::format::*
use std::mark::typeset::*
my prefix = args::get()[0]
my id = builtin::defer_text (\() -> prefix + (layout::here()).show)
say id.show
...
body"#;
    let new = || ManuscriptSession::new(Path::new("main.yu"), "paper", "site");
    let mut session = new();
    let (script, _) = session.compile(source.into(), |_| {}).unwrap();
    let mut out = Vec::new();
    let (_, boxes) = script
        .run_with_boxes(&mut out, 512, Host::Preview, &["Page ".into()])
        .unwrap();
    let frozen = boxes.freeze();
    for page in [1, 7, 1] {
        let replay = session.evaluate_frozen(&frozen).unwrap();
        let text = replay
            .evaluate(0, &mut |query, _| {
                assert_eq!(query, Query::Here);
                Ok(Answer::Number(page))
            })
            .unwrap();
        assert_eq!(text, format!("Page {page}"));
    }
    assert_eq!(out, b"0\n");

    let mut other = new();
    let (script, _) = other.compile(source.into(), |_| {}).unwrap();
    let (_, boxes) = script
        .run_with_boxes(&mut Vec::new(), 512, Host::Preview, &["Other ".into()])
        .unwrap();
    let other_run = boxes.freeze();
    assert!(other.evaluate_frozen(&frozen).is_none());
    assert!(other.evaluate_frozen(&other_run).is_some());
    assert!(other.compile("my broken =".into(), |_| {}).is_err());
    assert!(other.evaluate_frozen(&other_run).is_none());

    let (_, reused) = session
        .compile(source.replace("body", "edit").into(), |_| {})
        .unwrap();
    assert!(reused);
    assert!(session.evaluate_frozen(&frozen).is_none());
}
