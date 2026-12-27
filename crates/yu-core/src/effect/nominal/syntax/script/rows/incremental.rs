//! One successful revision per editor. Only the top-level, finalized
//! component pass participates. Reuse file bindings and lexical edges only
//! when their inputs agree. Relocation and runtime state are always fresh.
//! Code has separate keys at lowering and specialization.
//! See QualifiedExecution.Incremental.Code.sound.
use super::super::super::{
    branch::recursion::{ObjectCache, Objects},
    modules::{self, FileNames},
    surface::{Change, Surface, Update},
};
use super::*;
use crate::recursive::{branch::BodyCache, graph::Group as LexicalGroup};
use rowan::GreenNode;
use smallvec::SmallVec;
#[cfg(test)]
mod code_tests;
mod declarations;
mod deferred;
pub(in super::super) use deferred::Deferred;
mod edit;
#[cfg(test)]
mod edit_tests;
mod evidence;
mod insertion;
mod local;
mod order;
pub use edit::EditError;
#[cfg(test)]
mod front_tests;
mod pool;
mod quote;
pub(in super::super) use evidence::Evidence;

/// A single standard-prelude document, in memory. Dropping this value
/// releases its snapshot. Errors never publish a partial revision.
#[derive(Default)]
pub struct Incremental {
    previous: Snapshot,
    pool: pool::Pool,
    stats: InferenceStats,
}

/// Counters for the last request. SCC counts cover only the tracked
/// final pass. Fallback compilation has no tracked SCCs.
#[derive(Clone, Copy, Default, Debug)]
pub struct InferenceStats {
    /// The previous checked surface could be updated without a full parse.
    pub reused_syntax: bool,
    /// Bytes given to the parser for the accepted surface. Zero on token edits.
    /// A discarded local attempt is excluded when a full parse is needed.
    pub parsed_bytes: usize,
    /// Checked quotation initializers whose type inputs survived the edit.
    pub reused_quotes: usize,
    /// Direct reference edits located without rescanning the quote for type inputs.
    pub indexed_quotes: usize,
    /// Independent scalar leaf requests carried across a checked quote edit.
    pub reused_requests: usize,
    /// Requests re-keyed in a compatible quote. Full solves count neither.
    pub changed_requests: usize,
    /// Number of previous distinct file names kept, including across a fresh insertion.
    pub reused_names: usize,
    /// Ordinary function inputs read from the current file before solving.
    pub read_declarations: usize,
    /// Saved inputs rebound to this file's syntax and compiled symbols.
    pub shared_declarations: usize,
    /// Edges shared with the previous revision as one unchanged graph.
    pub reused_edges: usize,
    /// Prior lexical edges copied into a graph with new function ordinals.
    pub reindexed_edges: usize,
    /// Prior components shared or renumbered for the initial lexical pass.
    pub reused_components: usize,
    /// Functions whose lexical reads were resolved in this final pass.
    pub resolved_functions: usize,
    pub solved: usize,
    pub reused: usize,
    pub shared_nodes: usize,
    pub shared_schemes: usize,
    pub cached: usize,
    /// Distinct closed answers carried across an edit and used again.
    pub reused_dictionaries: usize,
    /// First-order objects eligible for reuse before relocation.
    pub generated_objects: usize,
    pub reused_objects: usize,
    /// First-order bodies reused under a new logical symbol numbering.
    pub reindexed_objects: usize,
    /// Specialized stack bodies, including the entry and initializers.
    pub generated_bodies: usize,
    pub reused_bodies: usize,
    /// Closed rendering IR fragments copied from the previous revision.
    pub reused_render_leaves: usize,
    pub reused_render_joins: usize,
    pub reused_render_cells: usize,
    /// Used the verified straight-line image builder for fixed scalars.
    pub direct_image: bool,
    /// Previously verified private append initializers, including moved slots.
    pub shared_render_cells: usize,
    pub shifted_render_cells: usize,
    /// Sibling subtrees replayed without walking their quoted syntax.
    pub render_siblings: usize,
}

impl Incremental {
    pub fn stats(&self) -> InferenceStats {
        self.stats
    }

    pub fn inspect_script(&mut self, text: Arc<str>) -> Result<(Script, Types), Diagnostic> {
        self.inspect(text, true)
    }

    fn inspect(&mut self, text: Arc<str>, reuse_code: bool) -> Result<(Script, Types), Diagnostic> {
        self.inspect_with(text, reuse_code, true)
    }

    fn inspect_with(
        &mut self,
        text: Arc<str>,
        reuse_code: bool,
        reuse_front: bool,
    ) -> Result<(Script, Types), Diagnostic> {
        let update = if reuse_front {
            self.previous.surface.as_ref().and_then(|(old, s)| {
                let flat;
                let before = match old {
                    Some(t) => t.as_ref(),
                    None => {
                        flat = s.root.text().to_string();
                        &flat
                    }
                };
                s.compare_or(before, &text, |first| {
                    self.previous.line_change(s, before, &text, first)
                })
            })
        } else {
            None
        };
        self.compile(Some(text), update, reuse_code, reuse_front)
    }

    fn compile(
        &mut self,
        text: Option<Arc<str>>,
        update: Option<Update>,
        reuse_code: bool,
        reuse_front: bool,
    ) -> Check<(Script, Types)> {
        self.stats = InferenceStats {
            cached: self.previous.entries.len(),
            ..InferenceStats::default()
        };
        let lib = Prelude::standard()?;
        let mut types = Vec::new();
        let mut next = Snapshot::default();
        let (surface, change) = match update {
            Some(u) => (u.surface, Some(u.change)),
            None => {
                let source = text.as_ref().expect("fresh source").clone();
                let prepared = lib.script_syntax(source, None, None, |_| {})?;
                let (surface, index) = Prelude::prepared_indexed(prepared, reuse_front)?;
                if index.is_some() {
                    next.flat = std::cell::OnceCell::from(index);
                }
                (surface, None)
            }
        };
        let mut revision = Revision {
            reuse_front,
            change,
            reuse_code,
            old: &self.previous,
            name_insertion: None,
            next: &mut next,
            pool: &mut self.pool,
            stats: InferenceStats::default(),
            compatible: false,
            insertion: None,
            added_header: None,
            isolated: None,
            recordable: false,
            retained: Vec::new(),
        };
        revision.stats.reused_syntax = revision.change.is_some();
        revision.stats.parsed_bytes = match &revision.change {
            Some(Change::Declaration { bytes, .. }) => *bytes,
            Some(_) => 0,
            None => usize::from(surface.root.text_range().end()),
        };
        if reuse_front {
            revision.next.surface = Some((text.clone(), surface.clone()));
        }
        let result = lib.compile_reporting(
            surface,
            super::super::Entry::new(None, text.as_ref()),
            false,
            Some(&mut types),
            None,
            Some(super::super::Reuse::Components(&mut revision)),
        );
        self.stats = revision.stats;
        self.stats.generated_bodies = revision.next.bodies.generated;
        self.stats.reused_bodies = revision.next.bodies.reused;
        self.stats.shared_render_cells = revision.next.bodies.shared_cells;
        self.stats.shifted_render_cells = revision.next.bodies.shifted_cells;
        self.stats.direct_image = revision.next.bodies.is_straight();
        self.stats.generated_objects = revision.next.objects.generated;
        self.stats.reused_objects = revision.next.objects.reused;
        self.stats.reindexed_objects = revision.next.objects.reindexed;
        self.stats.reused_dictionaries = revision.next.evidence.finish();
        let change = revision.change.take();
        if result.is_ok() {
            // Release the shared snapshot before moving any retained row.
            let names = revision.name_insertion.take();
            let insertion = revision.insertion;
            let header = revision.added_header.take();
            let isolated = revision.isolated.take();
            let retained = std::mem::take(&mut revision.retained);
            drop(revision);
            if let Some(names) = names {
                next.commit_names(&mut self.previous, names);
            }
            if let Some((gap, header)) = isolated {
                next.commit_isolated(&mut self.previous, gap, header);
            } else {
                next.commit_components(&mut self.previous, insertion, header, retained);
            }
            next.inherit_index(&mut self.previous, change);
            self.previous = next;
        } else {
            drop(revision);
        }
        self.stats.cached = self.previous.entries.len();
        self.pool.sweep();
        result.map(|image| (image, types))
    }
}

#[derive(Default)]
struct Snapshot {
    // Captured during projection when possible. Other surfaces are
    // checked on demand when an edit could splice whole declarations.
    flat: std::cell::OnceCell<Option<local::Index>>,
    surface: Option<(Option<Arc<str>>, Surface)>,
    quotes: HashMap<usize, quote::Checked>,
    // All retained declarations and interfaces stay borrowed until the
    // driver closes. Only the reversible name splice mutates the old file.
    names: std::cell::RefCell<FileNames>,
    declarations: declarations::Declarations,
    edges: Option<Rc<Vec<Candidates>>>,
    order: Option<Rc<Vec<LexicalGroup>>>,
    bodies: BodyCache,
    render: render::Saved,
    objects: Objects,
    environment: Vec<GreenNode>,
    evidence: Rc<Evidence>,
    entries: rustc_hash::FxHashMap<usize, Box<Component>>,
}

struct Component {
    inputs: Inputs,
    output: SmallVec<[Arc<Scheme>; 1]>,
}

#[derive(PartialEq, Eq)]
pub(super) struct Inputs {
    members: SmallVec<[(usize, GreenNode); 1]>,
    // Retain the target as well as its identity. Arena addresses can
    // only be compared while the corresponding allocations are live.
    dependencies: SmallVec<[(usize, Interface); 1]>,
}

struct Interface(Arc<Scheme>);
impl PartialEq for Interface {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}
impl Eq for Interface {}

pub(in super::super) struct Revision<'a> {
    change: Option<Change>,
    reuse_front: bool,
    reuse_code: bool,
    old: &'a Snapshot,
    name_insertion: Option<modules::NameInsertion>,
    next: &'a mut Snapshot,
    pool: &'a mut pool::Pool,
    stats: InferenceStats,
    compatible: bool,
    insertion: Option<insertion::Insertion>,
    // One verified new function header. Splice the shared prefix and
    // suffix only on publication, just like the lexical name table.
    added_header: Option<GreenNode>,
    // The solver saw only one standalone row. All old rows and the
    // lexical graph are still in the previous snapshot until publication.
    isolated: Option<(insertion::Insertion, GreenNode)>,
    recordable: bool,
    // First member of each validated component, in the old numbering.
    retained: Vec<usize>,
}

impl Revision<'_> {
    // Projection and the splice guard both verify every node before
    // publishing a name index. This excludes imports and written types.
    pub(in super::super) fn plain_script(&self) -> bool {
        match self.change {
            None => matches!(self.next.flat.get(), Some(Some(_))),
            Some(Change::Declaration { .. }) => true,
            Some(Change::Literal | Change::Text(None)) => {
                matches!(self.old.flat.get(), Some(Some(_)))
            }
            _ => false,
        }
    }

    pub(in super::super) fn previous_components(&self) -> usize {
        self.old.entries.len()
    }

    // Save only the initial lexical candidates. Actual method edges
    // discovered during solving must be recomputed in each revision.
    pub(super) fn references(
        &mut self,
        count: usize,
        resolve: impl Fn(usize) -> Candidates,
    ) -> Rc<Vec<Candidates>> {
        let resolve = |i| {
            self.stats.resolved_functions += 1;
            resolve(i)
        };
        if !self.reuse_front {
            return Rc::new((0..count).map(resolve).collect());
        }
        let edges = if matches!(self.change, Some(Change::Text(_) | Change::Literal))
            && self.compatible
            && let Some(edges) = &self.old.edges
            && edges.len() == count
        {
            self.stats.reused_edges = edges.iter().map(Candidates::len).sum();
            self.next.order = self.old.order.clone();
            edges.clone()
        } else if let Some(gap) = self.insertion
            && let Some(old) = &self.old.edges
            && old.len() + 1 == count
        {
            let next = gap.reindex(old, resolve, &mut self.stats.reindexed_edges);
            if let Some(order) = &self.old.order {
                self.next.order = gap.extend_order(order, &next[gap.at]).map(Rc::new);
            }
            Rc::new(next)
        } else {
            Rc::new((0..count).map(resolve).collect())
        };
        if let (Some(old), Some(_)) = (&self.old.order, &self.next.order) {
            self.stats.reused_components = old.len();
        } else {
            self.next.order = Some(Rc::new(partition(&edges, std::iter::empty()).members));
        }
        self.next.edges = Some(edges.clone());
        edges
    }

    pub(super) fn initial_order(&self) -> Option<Rc<Vec<LexicalGroup>>> {
        self.next.order.clone()
    }

    pub(in super::super) fn bodies(&mut self) -> Option<(&BodyCache, &mut BodyCache)> {
        self.reuse_code
            .then_some((&self.old.bodies, &mut self.next.bodies))
    }

    pub(in super::super) fn objects(&mut self) -> Option<ObjectCache<'_>> {
        self.reuse_code.then_some(ObjectCache {
            old: &self.old.objects,
            next: &mut self.next.objects,
            // The verified window ends in the inserted binding. An optional
            // REPL separator is a statement but has no logical symbol.
            fresh: match &self.change {
                Some(Change::Declaration {
                    removed,
                    added,
                    fresh: true,
                    ..
                }) => (removed.start + added).div_ceil(2).checked_sub(1),
                _ => None,
            },
        })
    }

    pub(in super::super) fn prepare(
        &mut self,
        d: &mut Driver<'_>,
        root: &Node,
        items: &[Node],
        group: &[Rc<Definition>],
    ) -> bool {
        // No imported files, companion edges or initialized weak bindings.
        // Compare headers in declaration order. The green trees include
        // token kinds and trivia, so hash collisions cannot certify a hit.
        if group
            .iter()
            .any(|f| f.position.is_none() || f.receiver.is_some() || f.local_loop.is_some())
        {
            return false;
        }
        // A published lexical graph covers only an eligible function group.
        // name_insertion witnesses an exact splice in a role-free file. In
        // particular it cannot replace an old initializer or add a method.
        let hint = self.previous_components().min(group.len());
        if let Some(gap) = &self.name_insertion
            && hint != 0
            && self
                .old
                .edges
                .as_ref()
                .is_some_and(|e| e.len() == self.old.environment.len())
            && group.len() == self.old.environment.len() + 1
        {
            let position = gap.statements.end - 1;
            let at = group.partition_point(|f| f.position.unwrap() < position);
            if group.get(at).is_some_and(|f| f.position == Some(position))
                && let Some(header) = modules::binding_header(&items[position].green())
                && modules::function_header(header)
            {
                self.insertion = Some(insertion::Insertion { at });
                self.added_header = Some(header.to_owned());
                if at < self.old.environment.len() {
                    self.next.entries.reserve(hint);
                }
                self.retained.reserve(hint);
                return true;
            }
        }
        let mut functions = 0;
        let mut values = false;
        let mut roles = false;
        use rowan::Language;
        let root = root.green();
        for n in root.children().filter_map(rowan::NodeOrToken::into_node) {
            let key = match yu_syntax::YulangLanguage::kind_from_raw(n.kind()) {
                K::BindingStatement => {
                    let Some(header) = modules::binding_header(n) else {
                        return false;
                    };
                    if modules::function_header(header) {
                        functions += 1;
                    } else {
                        // A computed value can export weak coordinates.
                        // Only the independently validated role table is safe.
                        values = true;
                    }
                    header
                }
                K::OperatorChain | K::PostfixIfExpression | K::ForStatement => continue,
                K::RoleDeclaration | K::ImplDeclaration | K::StructDeclaration => {
                    roles = true;
                    n
                }
                _ => return false,
            };
            self.next.environment.push(key.to_owned());
        }
        self.compatible = self.old.environment == self.next.environment;
        if roles {
            if self.reuse_code {
                d.render_code = Some(render::Cache::new(
                    self.compatible.then_some(&self.old.render),
                ));
            }
            if self.compatible {
                self.next.evidence.import(&self.old.evidence, &d.attached);
            }
            d.evidence = Some(self.next.evidence.clone());
        }
        let eligible = !values
            && functions == group.len()
            && group.iter().all(|f| {
                items
                    .get(f.position.unwrap())
                    .is_some_and(|n| n.kind() == K::BindingStatement)
            });
        if eligible {
            self.next.entries.reserve(hint);
            self.retained.reserve(hint);
        }
        if eligible && !roles && !self.compatible {
            self.insertion =
                insertion::Insertion::between(self.old, self.next, self.change.as_ref(), group);
        }
        eligible
    }

    pub(in super::super) fn finish_render(&mut self, cache: Option<render::Cache>) {
        if let Some(cache) = cache {
            self.next.bodies.try_straight = cache.recorded();
            self.next.render = cache.finish(&mut self.stats);
        }
    }

    pub(super) fn intern(&mut self, s: Scheme) -> Arc<Scheme> {
        let (scheme, eligible) = self.pool.intern(s, &mut self.stats);
        self.recordable &= eligible;
        scheme
    }

    pub(super) fn restore(
        &mut self,
        indices: &[usize],
        group: &[Rc<Definition>],
        schedule: &Schedule,
        pending: &mut Option<Inputs>,
    ) -> bool {
        self.recordable = true;
        self.stats.solved += 1;
        if schedule.changed {
            return false;
        }
        if let [i] = *indices
            && let Some(gap) = self.insertion
            && self.added_header.is_some()
            && let Some((old, scheme)) =
                gap.shared_singleton(self.old, self.next, group, i, &schedule.edges[i])
        {
            assert!(group[i].inferred.set(scheme.clone()).is_ok());
            self.retained.push(old);
            self.stats.solved -= 1;
            self.stats.reused += 1;
            return true;
        }
        // Keep the common singleton and its first edge inside the entry.
        // Larger components retain the same membership and dependency order.
        let mut members = SmallVec::with_capacity(indices.len());
        let mut dependencies = SmallVec::new();
        for &i in indices {
            let f = &group[i];
            let Some(item) = f.body.ancestors().find(|n| n.kind() == K::BindingStatement) else {
                return false;
            };
            members.push((i, item.green().into_owned()));
            for &target in &schedule.edges[i] {
                if let Some(s) = group[target].inferred.get() {
                    dependencies.push((target, Interface(s.clone())));
                }
            }
        }
        let inputs = Inputs {
            members,
            dependencies,
        };
        let first = indices[0];
        let hit = if self.compatible {
            self.old
                .entries
                .get(&first)
                .filter(|hit| hit.inputs == inputs)
                .map(|hit| (first, hit.as_ref()))
        } else {
            self.insertion
                .and_then(|gap| gap.lookup(self.old, first, &inputs))
        };
        if let Some((old, hit)) = hit {
            for (&i, s) in indices.iter().zip(&hit.output) {
                assert!(group[i].inferred.set(s.clone()).is_ok());
            }
            // A full reparse can match by content but have new green nodes.
            // Keep those current inputs so the old tree can be released.
            if inputs
                .members
                .iter()
                .zip(&hit.inputs.members)
                .all(|((_, a), (_, b))| std::ptr::eq(&**a, &**b))
            {
                // The solver only reads the new definitions. Leave the
                // old entry untouched until the entire revision succeeds.
                self.retained.push(old);
            } else {
                self.next.entries.insert(
                    first,
                    Box::new(Component {
                        inputs,
                        output: hit.output.clone(),
                    }),
                );
            }
            self.stats.solved -= 1;
            self.stats.reused += 1;
            return true;
        }
        *pending = Some(inputs);
        false
    }

    pub(super) fn record(
        &mut self,
        pending: Option<Inputs>,
        indices: &[usize],
        group: &[Rc<Definition>],
        schedule: &Schedule,
    ) {
        let Some(inputs) = pending else { return };
        // Every member must have an exact, immutable interface key.
        if !self.recordable {
            return;
        }
        // Candidate edges are hints. Do not publish when an actual
        // dependency was absent from the resolved component inputs.
        if let Some(observed) = &schedule.observed
            && !observed.is_empty()
        {
            let known: std::collections::HashSet<_> = indices
                .iter()
                .copied()
                .chain(inputs.dependencies.iter().map(|d| d.0))
                .collect();
            if observed.iter().any(|id| !known.contains(id)) {
                return;
            }
        }
        let mut output = SmallVec::with_capacity(indices.len());
        for &i in indices {
            let Some(s) = group[i].inferred.get() else {
                return;
            };
            output.push(s.clone());
        }
        self.next
            .entries
            .insert(indices[0], Box::new(Component { inputs, output }));
    }
}

impl Snapshot {
    fn commit_components(
        &mut self,
        previous: &mut Self,
        insertion: Option<insertion::Insertion>,
        header: Option<GreenNode>,
        retained: Vec<usize>,
    ) {
        let shift = insertion.filter(|gap| gap.at < previous.environment.len());
        if let Some(header) = header {
            let at = insertion.expect("verified insertion").at;
            self.environment = std::mem::take(&mut previous.environment);
            self.environment.insert(at, header);
        }
        // Compatible edits and appends preserve all old ordinals. When
        // every old component survived, transfer the table in one move.
        if shift.is_none() && retained.len() == previous.entries.len() && !retained.is_empty() {
            std::mem::swap(&mut self.entries, &mut previous.entries);
            self.entries.extend(previous.entries.drain());
            return;
        }
        for old in retained {
            let mut entry = previous.entries.remove(&old).expect("retained component");
            if let Some(gap) = shift {
                gap.relocate(&mut entry.inputs);
            }
            let first = entry.inputs.members[0].0;
            let previous = self.entries.insert(first, entry);
            debug_assert!(previous.is_none());
        }
    }
}
