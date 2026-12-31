//! Lower in the ordinary postorder. Cache only the append IR of a
//! closed string renderer. The VM still evaluates every instruction.
use super::super::yumark::{self, InlineStep, Leaf};
use super::*;

mod cells;
pub(super) use cells::Cells;
mod fragment;
mod members;
use members::Format;
mod path;
mod prose;
use fragment::Fragment;
use path::Visit;

// Only the suspended block quote consumes the surrounding format.
// Preserve any effect wrappers when applying the original value.
fn block_document(effects: &effects::Effects, value: &Data) -> bool {
    // Conditional branches may have distinct code and frozen environments.
    // Inspect only the alternatives, never execute an unselected branch.
    let mut pending: smallvec::SmallVec<[&Data; 2]> = smallvec::smallvec![value];
    let mut seen = std::collections::HashSet::new();
    let mut found = false;
    while let Some(value) = pending.pop() {
        match value {
            Data::Restricted(_, inner) => pending.push(inner.as_ref()),
            Data::Callback(cb) => pending.push(&cb.callee),
            Data::Closure(slot) if seen.insert(*slot) => {
                let Some(bodies) = effects.closure_bodies(*slot) else {
                    return false;
                };
                pending.extend(bodies);
            }
            Data::Closure(_) => (),
            Data::Lambda(_, lambda, 0)
                if lambda
                    .last_child()
                    .is_some_and(|body| body.kind() == K::BlockDocumentExpression) =>
            {
                found = true
            }
            _ => return false,
        }
    }
    found
}

// A sibling group contains only list items. Group by marker kind in
// the grammar, and use the first explicit number plus the sibling index.
// A quoted document inside an item has its own independent numbering.
pub(super) fn list_info(marker: &Node) -> Option<Data> {
    let item = marker.ancestors().find(|n| n.kind() == K::YmListItem)?;
    let list = item.parent()?;
    let depth = list
        .ancestors()
        .take_while(|n| matches!(n.kind(), K::YmList | K::YmListItem))
        .filter(|n| n.kind() == K::YmList)
        .count();
    let first = list
        .first_child()?
        .descendants()
        .find(|n| n.kind() == K::YmListMarker)?
        .first_token()?;
    let (kind, base) = match first.text().strip_suffix('.') {
        Some(digits) => (".", num_bigint::BigInt::parse_bytes(digits.as_bytes(), 10)?),
        None => ("-", 1.into()),
    };
    let fields = Fields::from([
        ("depth".into(), Data::literal(Value::Num(depth.into()))),
        ("kind".into(), Data::literal(Value::Text(kind.into()))),
        (
            "number".into(),
            Data::literal(Value::Num(base + item.index())),
        ),
        (
            "first".into(),
            Data::literal(Value::Bit(depth == 1 && item.index() == 0)),
        ),
    ]);
    Some(Data::Record(None, Rc::new(fields)))
}

#[doc(hidden)]
pub struct PrintJob<'a> {
    pub destination: &'a String,
    pub options: Result<&'a [String], &'a str>,
    pub documents: &'a mut Vec<(String, String)>,
}

/// Native compositors can append decimal metrics without making one
/// String per word. A stream exposes the same suffix to both sources.
/// Job options never affect the manuscript's own program arguments.
#[doc(hidden)]
pub enum PrintInputs<'a> {
    Stream(&'a [String], &'a [i32]),
    Documents(PrintJob<'a>, &'a [i32]),
}

impl Script {
    /// Supply compositor options without changing the manuscript's arguments.
    #[doc(hidden)]
    pub fn run_with_print_options(
        &self,
        out: &mut impl io::Write,
        depth: usize,
        args: &[String],
        resource: impl FnMut(&str) -> Result<Arc<str>, String>,
        options: &[String],
    ) -> Result<(Vec<String>, DeferredBoxes<'_>), RunError> {
        self.run_with_print_inputs(
            out,
            depth,
            args,
            resource,
            PrintInputs::Stream(options, &[]),
        )
    }

    /// Collect print jobs independently of console output and program arguments.
    #[doc(hidden)]
    pub fn run_with_print_job(
        &self,
        out: &mut impl io::Write,
        depth: usize,
        args: &[String],
        resource: impl FnMut(&str) -> Result<Arc<str>, String>,
        job: PrintJob<'_>,
    ) -> Result<(Vec<String>, DeferredBoxes<'_>), RunError> {
        self.run_with_print_inputs(out, depth, args, resource, PrintInputs::Documents(job, &[]))
    }

    #[doc(hidden)]
    pub fn run_with_print_inputs(
        &self,
        out: &mut impl io::Write,
        depth: usize,
        args: &[String],
        resource: impl FnMut(&str) -> Result<Arc<str>, String>,
        inputs: PrintInputs<'_>,
    ) -> Result<(Vec<String>, DeferredBoxes<'_>), RunError> {
        self.execute(
            out,
            depth,
            Host::Native,
            args,
            resource,
            |_, _, _| {},
            inputs,
        )
    }

    /// Collect one editor export without granting native file or network access.
    /// The print profile is independent of the manuscript's program arguments.
    #[doc(hidden)]
    pub fn run_preview_print_job(
        &self,
        out: &mut impl io::Write,
        depth: usize,
        resource: impl FnMut(&str) -> Result<Arc<str>, String>,
        report: impl FnOnce(&str, &Arc<str>, std::ops::Range<usize>),
        job: PrintJob<'_>,
    ) -> Result<(), RunError> {
        self.execute(
            out,
            depth,
            Host::Preview,
            &[],
            resource,
            report,
            PrintInputs::Documents(job, &[]),
        )?;
        Ok(())
    }
}

impl Prelude {
    /// Instrument a single layout image. The host explicitly identifies a
    /// format and its string metadata slot. Ordinary compilations, calls,
    /// joins and paragraph wrappers never receive an implicit argument.
    /// A format without this field does not participate in instrumentation.
    pub fn compile_with_render_sites(
        &self,
        text: Arc<str>,
        file: &std::path::Path,
        format: &'static str,
        field: &'static str,
    ) -> Result<Script, Diagnostic> {
        let mut lib = self.clone();
        lib.render_site = Some((format, field));
        lib.compile_at(text, Some(file), false)
    }

    /// Offer quoted formula text to a typesetter using the same parsed file.
    /// No embedding is evaluated to discover the strings.
    pub fn compile_with_math_literals(
        &self,
        text: Arc<str>,
        file: &std::path::Path,
        format: &'static str,
        field: &'static str,
        mut literal: impl FnMut(&str),
    ) -> Result<Script, Diagnostic> {
        let mut lib = self.clone();
        lib.render_site = Some((format, field));
        let surface = lib.surface_at(text.clone(), Some(file), None)?;
        let link = lib.link_script(&surface, Some(file), false, None, None)?;
        math_literals(&surface.root, link.as_ref(), &mut literal);
        lib.compile_linked(
            surface,
            &link,
            Entry::new(Some(file), Some(&text)),
            false,
            None,
            None,
            None,
        )
    }
}

pub(super) fn math_literals(
    root: &Node,
    link: Option<&super::super::modules::Link>,
    mut literal: impl FnMut(&str),
) {
    file_literals(root, &mut literal);
    if let Some(link) = link {
        for (child, _) in &link.sources {
            file_literals(child, &mut literal);
        }
    }
}

pub(super) fn file_literals(root: &Node, literal: &mut impl FnMut(&str)) {
    // Only token spelling matters. No parent handles, offsets or other
    // red nodes are needed, even for a deeply nested source.
    let green = root.green();
    let mut stack = vec![green.children()];
    while let Some(children) = stack.last_mut() {
        match children.next() {
            None => {
                stack.pop();
            }
            Some(rowan::NodeOrToken::Node(child)) => stack.push(child.children()),
            Some(rowan::NodeOrToken::Token(tok)) => {
                if tok.kind() == K::MathSymbol.into()
                    && let Some(s) = yumark::math::text_atom(tok.text())
                {
                    literal(s);
                }
            }
        }
    }
}

#[derive(Default)]
pub(super) struct Cache {
    edit: Option<path::Edit>,
    old: Saved,
    next: Vec<Run>,
    reused: Reused,
}

#[derive(Default)]
struct Reused {
    leaves: usize,
    joins: usize,
    cells: usize,
    siblings: usize,
}

#[derive(Default, Clone)]
pub(super) struct Saved {
    runs: Rc<Vec<Run>>,
    #[cfg(test)]
    pub classic: bool,
    #[cfg(test)]
    pub expand: bool,
    #[cfg(test)]
    pub individual: bool,
}

struct Run {
    start: rowan::TextSize,
    owner: String,
    depth: usize,
    code: Vec<Option<Rc<Fragment>>>,
    // Absolute end slot of each postorder operation in this revision.
    ends: Vec<usize>,
}

impl Cache {
    pub(super) fn new(old: Option<&Saved>) -> Self {
        Self {
            old: old.cloned().unwrap_or_default(),
            ..Self::default()
        }
    }

    pub(super) fn recorded(&self) -> bool {
        #[cfg(test)]
        if self.old.classic {
            return false;
        }
        !self.next.is_empty()
    }

    pub(super) fn finish(self, stats: &mut InferenceStats) -> Saved {
        stats.render_siblings = self.reused.siblings;
        stats.reused_render_leaves = self.reused.leaves;
        stats.reused_render_joins = self.reused.joins;
        stats.reused_render_cells = self.reused.cells;
        Saved {
            runs: Rc::new(self.next),
            #[cfg(test)]
            classic: false,
            #[cfg(test)]
            expand: false,
            #[cfg(test)]
            individual: false,
        }
    }

    fn start(
        &mut self,
        d: &Driver<'_>,
        format: &Format,
        site: &Node,
        count: usize,
    ) -> Option<Cursor<'_>> {
        let owner = format.owner()?;
        format.text(d, "render_inline", site)?;
        let size = count * 2 - 1;
        let previous = self
            .old
            .runs
            .get(self.next.len())
            .filter(|run| run.owner == owner && run.depth == d.depth && run.code.len() == size);
        let run = self.next.len();
        self.next.push(Run {
            start: site.text_range().start(),
            owner: owner.to_owned(),
            depth: d.depth,
            code: Vec::with_capacity(size),
            ends: Vec::with_capacity(size),
        });
        Some(Cursor {
            run,
            #[cfg(test)]
            expand: self.old.expand,
            #[cfg(test)]
            individual: self.old.individual,
            previous,
            current: self.next.last_mut()?,
            joins: format.join(d, site).is_some(),
            reused: &mut self.reused,
        })
    }
}

struct Cursor<'a> {
    run: usize,
    #[cfg(test)]
    expand: bool,
    #[cfg(test)]
    individual: bool,
    previous: Option<&'a Run>,
    current: &'a mut Run,
    joins: bool,
    reused: &'a mut Reused,
}

// An uncached child makes the entire enclosing join ineligible.
// A regenerated child may feed a saved parent in the *next* revision.
#[derive(Clone, Copy, PartialEq)]
enum State {
    Dynamic,
    Fresh,
    Hit,
}

enum Drawing {
    Splice(path::Path),
    Full(yumark::RunPlan),
}

enum Inputs<'a> {
    One(&'a Leaf, Data),
    Pair(Data, Data),
}

struct Drawn {
    value: Data,
    origin: usize,
    state: State,
}

impl Cursor<'_> {
    fn replay(
        &mut self,
        d: &mut Driver<'_>,
        origin: usize,
        input: &Option<Arc<str>>,
    ) -> Option<Data> {
        // Equal leaf counts give identical postorder positions. Both
        // children must have hit for a join to see the same local layout.
        let chunk = self.previous?.code.get(self.current.code.len())?.as_ref()?;
        if &chunk.input != input {
            return None;
        }
        let start = d.cells.len();
        let value = chunk.emit(d, origin);
        self.reused.cells += d.cells.len() - start;
        if input.is_some() {
            self.reused.leaves += 1;
        } else {
            self.reused.joins += 1;
        }
        self.current.code.push(Some(chunk.clone()));
        self.current.ends.push(d.cells.len());
        Some(value)
    }
}

impl Driver<'_> {
    pub(super) fn render_document(&mut self, env: &mut Env, n: &Node) -> Check<Data> {
        self.render_contents(env, n)
            .map_err(|e| self.document_origin(n, e))
    }

    fn render_contents(&mut self, env: &mut Env, n: &Node) -> Check<Data> {
        let format = env
            .get(yumark::FORMAT)
            .cloned()
            .ok_or_else(|| unsupported(n))?;
        let format = Format::new(format);
        let path = self
            .render_code
            .as_ref()
            .and_then(|c| c.path(self, &format, n));
        if let Some(path) = path {
            return self.draw_run(env, n, &format, Drawing::Splice(path), None);
        }
        match yumark::plan(n)? {
            yumark::Plan::Scoped(steps) => {
                let mut local = env.clone();
                let mut items = Vec::new();
                for step in steps {
                    match step {
                        yumark::Step::Define(item) => {
                            if let Some(group) = self.decisions.local_groups.get(&item) {
                                group.install(&mut local);
                            } else {
                                self.statement(&mut local, &item)?;
                            }
                        }
                        yumark::Step::Draw(p) => items.push(self.draw_run(
                            &mut local,
                            n,
                            &format,
                            Drawing::Full(p.into()),
                            None,
                        )?),
                    }
                }
                if items.len() == 1 {
                    return Ok(items.pop().unwrap());
                }
                self.pack_blocks(env, n, format.value, items)
            }
            yumark::Plan::Single(plan) => self.draw_run(env, n, &format, Drawing::Full(plan), None),
            yumark::Plan::Blocks(ps) => self.draw_blocks(env, n, format, ps),
        }
    }

    fn draw_blocks(
        &mut self,
        env: &mut Env,
        n: &Node,
        format: Format,
        mut ps: Vec<yumark::Paragraph>,
    ) -> Check<Data> {
        if let Some(gaps) = self.paragraph_inputs(n, format.owner(), &mut ps)? {
            return self.draw_segments(env, n, format, ps, &gaps);
        }
        let mut items = Vec::with_capacity(ps.len());
        let mut shared = document::InlineBodies::for_blocks(self, format.owner(), &ps);
        for p in ps {
            items.push(self.draw_run(env, n, &format, Drawing::Full(p.into()), shared.as_mut())?);
        }
        if let Some(bodies) = shared {
            bodies.finish(self);
        }
        self.pack_blocks(env, n, format.value, items)
    }

    fn pack_blocks(&mut self, env: &Env, n: &Node, format: Data, items: Vec<Data>) -> Check<Data> {
        let name = self.block_collection(env.position, n)?.to_owned();
        let seq = self.block_list(n, &format, items)?;
        self.render_blocks(env, n, format, name, seq)
    }

    fn block_list(&mut self, n: &Node, format: &Data, mut items: Vec<Data>) -> Check<Data> {
        let Data::Record(Some(owner), _) = format else {
            return Err(mismatch(n));
        };
        let (role, _) = self
            .attached
            .renderer("render_block", n)
            .ok_or_else(|| unsupported(n))?;
        let element = self
            .attached
            .layouts
            .get(owner)
            .and_then(|l| l.projected(role.id))
            .ok_or_else(|| mismatch(n))?;
        let seq = match element {
            attached::Upper::Nominal(id) if items.is_empty() => {
                let (owner, _) = self
                    .attached
                    .layout_by_id(id)
                    .ok_or_else(|| unsupported(n))?;
                self.empty_record_list(owner.to_string(), n)?
            }
            attached::Upper::Nominal(_) => Data::Columns(
                self.pack_columns(&mut items, n)?
                    .ok_or_else(|| mismatch(n))?,
            ),
            attached::Upper::Scalar(base) => {
                let list = self.pack(items, n)?;
                Data::Sequence(self.pin_list(list, base, n)?)
            }
        };
        Ok(seq)
    }

    fn render_blocks(
        &mut self,
        env: &Env,
        n: &Node,
        format: Data,
        name: String,
        seq: Data,
    ) -> Check<Data> {
        let fields = Fields::from([("items".into(), seq)]);
        let key = self.construct(name, Data::Record(None, Rc::new(fields)), n)?;
        self.call_dictionary(env, format, "render_block", key, n, n)
    }

    pub(super) fn block_collection(&self, position: Option<usize>, n: &Node) -> Check<&str> {
        let missing = || error(n, Cause::Unknown("blocks".into()));
        let name = match self.link {
            Some(link) if !link.flat => link
                .local_structure(position, "blocks", n)?
                .ok_or_else(missing)?,
            _ => "blocks",
        };
        let shape = self.shapes.get(name).ok_or_else(missing)?;
        let layout = self.attached.layouts.get(name).ok_or_else(missing)?;
        if shape.positional
            || shape.ordered.len() != 1
            || shape.ordered[0].0 != "items"
            || layout.arity != 1
            || !layout.in_list(0)
        {
            return Err(mismatch(n));
        }
        Ok(name)
    }

    fn draw_run(
        &mut self,
        env: &mut Env,
        n: &Node,
        format: &Format,
        drawing: Drawing,
        shared: Option<&mut document::InlineBodies>,
    ) -> Check<Data> {
        let (method, count, paragraph) = match &drawing {
            Drawing::Splice(p) => (
                "render_inline",
                p.len(),
                n.kind() == K::BlockDocumentExpression,
            ),
            Drawing::Full(plan) => (plan.method, plan.leaves.len(), plan.paragraph),
        };
        // A chapter is already a block in this format. Passing it
        // through RenderBlock again would wrap or escape it a second time.
        if let Drawing::Full(plan) = &drawing
            && let [Leaf::Embedded(node)] = plan.leaves.as_slice()
            && let Some(position) = self.link.and_then(|l| l.chapter(node))
        {
            return self.draw_chapter(env, format.value.clone(), position, node);
        }
        self.attached
            .renderer(method, n)
            .ok_or_else(|| unsupported(n))?;
        if count > 1 {
            self.attached.join_inline(n).ok_or_else(|| unsupported(n))?;
        }
        // A nested quote cannot borrow its enclosing traversal's cursor.
        let mut cache = self.render_code.take();
        let mut cursor = cache.as_mut().and_then(|c| {
            if method != "render_inline" || count < 2 {
                return None;
            }
            c.start(self, format, n, count)
        });
        let mut local = if shared.is_none() {
            document::InlineBodies::for_run(self, format.owner(), method, count)
        } else {
            None
        };
        let mut bodies = shared
            .filter(|_| method == "render_inline")
            .or(local.as_mut());
        let mut visit = |event: Visit<'_>| {
            let step = match event {
                Visit::Step(step) => step,
                Visit::Sibling(len) => {
                    return Ok(cursor.as_mut().expect("prechecked path").sibling(self, len));
                }
            };
            let origin = self.cells.len();
            let (origin, state, input, args, site) = match step {
                InlineStep::Leaf(leaf) => {
                    let read = |d: &mut Self, env: &mut Env| -> Check<_> {
                        Ok(match leaf {
                            Leaf::Text { value, span } => {
                                let expr = d.document_text(n, span.start, value);
                                (Data::Scalar(Base::Str, expr), n)
                            }
                            Leaf::Embedded(node) => {
                                (d.expr(env, &one(node, K::OperatorChain)?)?, node)
                            }
                        })
                    };
                    if let Some(bodies) = &mut bodies
                        && let Some(value) = bodies.draw(self, n, leaf, |d| {
                            let (key, site) = read(d, env)?;
                            d.draw_leaf(env, n, format, method, key, site, |d| {
                                d.document_site(n, leaf)
                            })
                        })?
                    {
                        return Ok(Drawn {
                            value,
                            origin,
                            state: State::Dynamic,
                        });
                    }
                    let (key, site) = read(self, env)?;
                    let input = match &key {
                        Data::Scalar(Base::Str, Expr::Literal(Value::Text(text)))
                            if cursor.is_some() && self.cells.len() == origin =>
                        {
                            Some(text.clone())
                        }
                        _ => None,
                    };
                    let state = if input.is_some() {
                        State::Hit
                    } else {
                        State::Dynamic
                    };
                    (origin, state, input, Inputs::One(leaf, key), site)
                }
                InlineStep::Join(l, r) => {
                    let state = match (l.state, r.state) {
                        _ if !cursor.as_ref().is_some_and(|c| c.joins) => State::Dynamic,
                        (State::Hit, State::Hit) => State::Hit,
                        (State::Dynamic, _) | (_, State::Dynamic) => State::Dynamic,
                        _ => State::Fresh,
                    };
                    (l.origin, state, None, Inputs::Pair(l.value, r.value), n)
                }
            };
            let start = self.cells.len();
            let steps = self.steps.len();
            if let Some(c) = cursor.as_mut()
                && state == State::Hit
                && let Some(value) = c.replay(self, origin, &input)
            {
                return Ok(Drawn {
                    value,
                    origin,
                    state: State::Hit,
                });
            }
            let value = match args {
                Inputs::One(leaf, key) => {
                    self.draw_leaf(env, n, format, method, key, site, |d| {
                        d.document_site(n, leaf)
                    })?
                }
                Inputs::Pair(Data::Scalar(Base::Str, ref l), Data::Scalar(Base::Str, ref r))
                    if let Some(member) = format.join(self, n) =>
                {
                    member.apply(self, l, Some(r))?
                }
                Inputs::Pair(left, right) => self.call_unary(
                    apply::CallScope::direct(env),
                    format.value.clone(),
                    "join_inline",
                    attached::UnaryArgs::Pair(left, right),
                    n,
                    n,
                )?,
            };
            let mut saved = State::Dynamic;
            if let Some(c) = cursor.as_mut() {
                let part = if state == State::Dynamic {
                    None
                } else {
                    Fragment::save(self, input, origin, start, steps, &value)
                };
                if part.is_some() {
                    saved = State::Fresh;
                }
                c.current.code.push(part);
                c.current.ends.push(self.cells.len());
            }
            Ok::<_, Diagnostic>(Drawn {
                value,
                origin,
                state: saved,
            })
        };
        let result = match drawing {
            Drawing::Splice(path) => path.fold(visit).map(Some),
            Drawing::Full(plan) => {
                yumark::fold_inline(&plan.leaves, |step| visit(Visit::Step(step)))
            }
        };
        if let Some(bodies) = local {
            bodies.finish(self);
        }
        self.render_code = cache;
        let drawn = result?.ok_or_else(|| unsupported(n))?.value;
        if paragraph {
            self.draw_paragraph(env, n, format, drawn)
        } else {
            Ok(drawn)
        }
    }

    fn draw_leaf(
        &mut self,
        env: &Env,
        n: &Node,
        format: &Format,
        method: &str,
        key: Data,
        site: &Node,
        marker: impl FnOnce(&Self) -> Expr,
    ) -> Check<Data> {
        // A standalone document produces a block directly. Rendering its
        // result again would add a second paragraph or escape it twice.
        if method == "render_block" && block_document(&self.effects, &key) {
            return self.supply(env, key, format.value.clone(), site);
        }
        let mut receiver = None;
        if let Some((owner, slot)) = self.lib.render_site
            && let Data::Record(Some(id), fields) = &format.value
            && id == owner
            && fields.contains_key(slot)
        {
            if !matches!(fields.get(slot), Some(Data::Scalar(Base::Str, _))) {
                return Err(mismatch(site));
            }
            let marker = marker(self);
            let mut fields = fields.as_ref().clone();
            fields.insert(slot.to_owned(), Data::Scalar(Base::Str, marker));
            receiver = Some(Data::Record(Some(id.clone()), Rc::new(fields)));
        }
        if let Data::Scalar(Base::Str, expr) = &key
            && let Some(member) = format.text(self, method, n)
        {
            member.apply(self, expr, None)
        } else {
            let receiver = receiver.unwrap_or_else(|| format.value.clone());
            self.call_dictionary(env, receiver, method, key, site, n)
        }
    }

    fn draw_paragraph(&mut self, env: &Env, n: &Node, format: &Format, drawn: Data) -> Check<Data> {
        self.attached
            .renderer("render_block", n)
            .ok_or_else(|| unsupported(n))?;
        if let Data::Scalar(Base::Str, expr) = &drawn
            && let Some(member) = format.text(self, "render_block", n)
        {
            return member.apply(self, expr, None);
        }
        self.call_dictionary(env, format.value.clone(), "render_block", drawn, n, n)
    }
}

// Interactive document runs already have their own formula inputs.
// Retain a plan beyond this visit only for register lowering.
pub(super) enum Formula {
    Local(Vec<yumark::math::Part>),
    Shared(Rc<[yumark::math::Part]>),
}

impl Formula {
    pub(super) fn parts(&self) -> &[yumark::math::Part] {
        match self {
            Self::Local(v) => v,
            Self::Shared(v) => v,
        }
    }
}

impl Driver<'_> {
    pub(super) fn formula_plan(&self, n: &Node) -> Check<Formula> {
        if let Some(capture) = &self.cps {
            capture.formula(n).map(Formula::Shared)
        } else {
            yumark::math::plan(n).map(Formula::Local)
        }
    }

    pub(super) fn formula(&mut self, env: &mut Env, n: &Node) -> Check<Data> {
        use yumark::math::Part;
        if let Some(value) = self.document_formula(n) {
            return self.formula_value(value, n);
        }
        let formula = self.formula_plan(n)?;
        let parts = formula.parts();
        if let [Part::Text(text)] = parts {
            let value = self.literal_formula(n, text);
            return self.formula_value(value, n);
        }
        let mut values = Vec::with_capacity(parts.len());
        for part in parts {
            values.push(match part {
                Part::Text(s) => product::text(s),
                Part::Embed(expr) => {
                    let Data::Record(Some(name), fields) = self.expr(env, expr)? else {
                        return Err(mismatch(expr));
                    };
                    if name != "math" {
                        return Err(mismatch(expr));
                    }
                    // A partially applied function can return an inferred
                    // field. Constrain it just like a direct string operand.
                    fields
                        .get("mathml")
                        .ok_or_else(|| mismatch(expr))?
                        .clone()
                        .require(Base::Str, expr)?
                }
            });
        }
        self.formula_value(product::join(values.into_iter()), n)
    }

    fn formula_value(&mut self, value: Expr, n: &Node) -> Check<Data> {
        let field = Data::Scalar(Base::Str, value);
        let fields = Fields::from([("mathml".into(), field)]);
        self.construct("math".into(), Data::Record(None, Rc::new(fields)), n)
    }
}
