//! Source decisions already made by the checker. A single site can
//! occur at several instantiations. Retain a static target only when
//! they agree, or collect a dictionary per call. No slot or VM instruction escapes in Facts.
use super::super::super::{declarations, yumark::math};
use super::super::{Data, Driver, K, Node, bindings, poly};
use super::program::Shape;
use crate::{interval::Base, recursive::branch::recognizer::Rule};
use rustc_hash::FxHashMap;
#[cfg(not(target_family = "wasm"))]
use serde::{Deserialize, Serialize};
use std::sync::Arc;

mod precision;
pub(super) use precision::Promotion;

// During checking only. Discard type variables at the phase boundary.
#[derive(Default)]
pub(in super::super) struct Capture {
    facts: Facts,
    // Sites where a value entered a named type without a conversion.
    uncast: rustc_hash::FxHashSet<Node>,
    // Diagnostics still point to the invocation. The conversion is
    // performed after evaluating the definition, never on its final actual.
    pub(in super::super) cast_result: Option<(Node, Node)>,
    formulas: std::cell::RefCell<FxHashMap<Node, std::rc::Rc<[math::Part]>>>,
    pub(in super::super) active: Option<usize>,
    pub(in super::super) comparison: precision::Comparison,
    uses: precision::Uses,
    columns: Vec<(Node, usize, Container)>,
    other_results: Vec<Node>,
    local_reads: Option<rustc_hash::FxHashSet<Node>>,
    pub(in super::super) pins: FxHashMap<usize, Base>,
}

#[derive(Default, Clone, Copy, Debug)]
#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
pub(super) struct Reentry {
    pub jump: bool,
    pub invoke: bool,
}

#[derive(Clone)]
pub(in super::super) struct EvidenceSite {
    site: Node,
    parent: Option<usize>,
}

pub(super) struct Visit {
    pub owner: Node,
    pub call: Node,
    pub parent: Option<usize>,
    pub method: bool,
    invoke: bool,
}

pub(super) struct MethodUses {
    pub owner: Node,
    pub calls: FxHashMap<usize, Selection>,
}

#[derive(Default)]
pub(in super::super) struct Facts {
    chains: FxHashMap<Node, std::rc::Rc<super::super::expression::Chain>>,
    pub(super) enum_imports: FxHashMap<Node, String>,
    pub(super) reference_imports: Option<rustc_hash::FxHashSet<Node>>,
    pub(super) hosts: FxHashMap<Node, super::super::host::Location>,
    pub(super) visits: Vec<Visit>,
    evidence_sites: FxHashMap<usize, EvidenceSite>,
    pub(super) opening: rustc_hash::FxHashSet<Node>,
    pub(super) targets: FxHashMap<Node, rustc_hash::FxHashSet<Node>>,
    pub(super) returning: rustc_hash::FxHashSet<Node>,
    pub(super) scalar: rustc_hash::FxHashSet<Node>,
    pub(super) open: FxHashMap<Node, Reentry>,
    pub(super) separate: rustc_hash::FxHashSet<Node>,
    pub(super) replies: rustc_hash::FxHashSet<Node>,
    pub(super) jumps: rustc_hash::FxHashSet<Node>,
    pub(super) methods: FxHashMap<Node, MethodUses>,
    pub(super) companions: FxHashMap<Node, usize>,
    pub(super) flow: bool,
    pub(super) control_names: bool,
    pub(super) local_reads_open: bool,
    pub(super) custom_reads: rustc_hash::FxHashSet<Node>,
    pub(super) custom_writes: rustc_hash::FxHashSet<Node>,
    pub(super) reference_args: rustc_hash::FxHashSet<Node>,
    pub(super) formulas: FxHashMap<Node, std::rc::Rc<[math::Part]>>,
    pub(super) rules: FxHashMap<Node, Option<Arc<Rule>>>,
    pub(super) scalar_bindings: FxHashMap<Node, super::super::formals::ScalarBinding>,
    pub(super) representations: FxHashMap<Node, Option<Shape>>,
    pub(super) mixed_numbers: FxHashMap<Node, Shape>,
    pub(super) erased: FxHashMap<Node, u64>,
    pub(super) calls: FxHashMap<Node, Insertion>,
    pub(super) buffered: FxHashMap<Node, bool>,
    pub(super) scopes: FxHashMap<Node, Vec<Node>>,
    pub(super) groups: FxHashMap<Node, Vec<crate::recursive::graph::Group>>,
    pub(super) statements: FxHashMap<Node, bindings::LocalStep>,
    pub(super) operators: FxHashMap<(Node, u32), Selection>,
    pub(super) infix_bodies: FxHashMap<Node, Node>,
    pub(super) signatures: FxHashMap<Node, Signature>,
    pub(super) selections: FxHashMap<Node, Selection>,
    pub(super) displays: FxHashMap<Node, Selection>,
    pub(super) casts: FxHashMap<Node, Option<Box<[Node]>>>,
    pub(super) types: declarations::Scope,
    pub(super) equal_tags: FxHashMap<String, Node>,
    pub(super) equal_elements: FxHashMap<String, Node>,
    pub(super) error_values: FxHashMap<Node, ErrorValue>,
    pub(super) lifts: FxHashMap<Node, Vec<(String, String)>>,
    pub(super) floor_calls: Vec<precision::FloorUse>,
    floors: FxHashMap<(Node, u32), precision::Limits>,
    pub(super) numeric: FxHashMap<Node, super::super::rows::arithmetic::Plan>,
    pub(super) float_cells: FxHashMap<Node, bool>,
    pub(super) assignments: FxHashMap<Node, Result<Option<Base>, ()>>,
    // A body-backed Fold has no finite projection list for Step.
    pub(super) dynamic_traversal: Option<Node>,
    pub(super) traversals: FxHashMap<String, std::rc::Rc<[String]>>,
    pub(super) layouts:
        std::collections::HashMap<String, std::sync::Arc<super::super::attached::Layout>>,
    pub(super) shapes: super::super::Shapes,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub(in super::super) enum Selection {
    Field,
    ListIndex,
    ReadReference,
    RunReference,
    Label,
    Effect(String),
    Default(String),
    Arithmetic(super::super::Arithmetic),
    Method(Node),
    Key(String),
    Other,
    Mixed,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in super::super) enum ErrorValue {
    Payload,
    Fields,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Insertion {
    Ordinary,
    Explicit,
    Empty,
    Strict,
    ByValue,
    Mixed,
}

pub(super) struct Signature {
    pub(super) ordinary: Option<std::rc::Rc<super::super::effects::MethodArgument>>,
    pub(super) pair: bool,
    pub(super) output: Option<Base>,
}

enum Container {
    Dense,
    List(usize),
}

impl Container {
    fn read(value: &Data) -> Option<(usize, Self)> {
        use super::super::lists::RowShape;
        Some(match value {
            Data::Dense(v) => (v.data, Container::Dense),
            Data::Sequence(id) => (*id, Container::List(1)),
            Data::Columns(xs) => {
                let mut shape = &xs.shape;
                let mut depth = 1;
                while let RowShape::List(element) = shape {
                    depth += 1;
                    shape = element;
                }
                if *shape != RowShape::Leaf {
                    return None;
                }
                let slot = *xs.last()?;
                (slot, Container::List(depth))
            }
            _ => return None,
        })
    }
}

impl Facts {
    // A partial method can be selected when a callback receives its
    // argument. Skip intervening callers which do not contain this site.
    pub(super) fn enclosing_visit(
        &self,
        from: Option<usize>,
        site: &Node,
        accept: impl Fn(&Node) -> bool,
    ) -> Option<usize> {
        std::iter::successors(from, |&i| self.visits[i].parent).find(|&i| {
            let owner = &self.visits[i].owner;
            accept(owner)
                && owner.text_range().contains_range(site.text_range())
                && site.ancestors().any(|n| &n == owner)
        })
    }

    // Only dictionary selection travels with the function. Control
    // flow and recursion keep the call site which entered the body.
    pub(super) fn dictionary_site(&self, i: usize) -> (&Node, Option<usize>) {
        if let Some(first) = self.evidence_sites.get(&i) {
            (&first.site, first.parent)
        } else {
            let visit = &self.visits[i];
            (&visit.call, visit.parent)
        }
    }

    pub(super) fn operands(&self, n: &Node) -> Option<&[Node]> {
        match &**self.chains.get(n)? {
            super::super::expression::Chain::Application { nodes, .. } => Some(nodes),
            _ => None,
        }
    }
}

impl Capture {
    pub(in super::super) fn new(target: &super::Target<'_>, control_names: bool) -> Self {
        let mut capture = Self::default();
        capture.facts.control_names = control_names;
        // Keep the comparison tool and explicit experiment on their
        // own import surface, even when the checker can certify more.
        if matches!(target, super::Target::Prefer(_) | super::Target::Debug(_)) {
            capture.facts.reference_imports = Some(Default::default());
            capture.local_reads = Some(Default::default());
        }
        capture
    }

    // The spelling at the annotation can be an alias with a different
    // arity or slot order. Only fixed numeric arguments are independent
    // of the current instantiation.
    pub(in super::super) fn mixed_numbers(
        &mut self,
        ty: &Node,
        fields: &[(String, super::super::attached::Column)],
        args: &[super::super::kinds::Term],
    ) {
        use super::super::{
            attached::Column,
            kinds::{Constructor, Head},
        };
        let number = |col: &Column| {
            let Column::Parameter(slot) = col else {
                return None;
            };
            match args[*slot].head {
                Head::Known(Constructor::Scalar(base @ (Base::Rat | Base::Float))) => {
                    Some(Shape::Number(base))
                }
                _ => None,
            }
        };
        if !self.facts.mixed_numbers.contains_key(ty)
            && fields.iter().any(|(_, col)| number(col).is_some())
        {
            let shapes = fields
                .iter()
                .map(|(_, col)| number(col))
                .collect::<Vec<_>>();
            self.facts
                .mixed_numbers
                .insert(ty.clone(), Shape::Structure(shapes.into()));
        }
    }

    // A formula can be instantiated repeatedly. Share the ordered holes
    // and literal fragments, never their answers.
    pub(in super::super) fn formula(&self, node: &Node) -> super::Check<std::rc::Rc<[math::Part]>> {
        use std::collections::hash_map::Entry;
        let mut plans = self.formulas.borrow_mut();
        let parts = match plans.entry(node.clone()) {
            Entry::Occupied(e) => e.into_mut(),
            Entry::Vacant(e) => e.insert(math::plan(node)?.into()),
        };
        Ok(parts.clone())
    }

    pub(in super::super) fn open_enum(&mut self, node: &Node, owner: String) {
        self.facts.enum_imports.insert(node.clone(), owner);
    }

    pub(in super::super) fn open_reference(&mut self, node: &Node) {
        if let Some(opened) = &mut self.facts.reference_imports {
            opened.insert(node.clone());
        }
    }

    pub(in super::super) fn host_call(
        &mut self,
        application: Node,
        location: super::super::host::Location,
    ) {
        self.facts.hosts.insert(application, location);
    }

    // Preserve the direct read before the first argument of a callback.
    // A parameter forwarding the same closure cannot replace this site.
    pub(in super::super) fn callback(
        &self,
        env: &super::super::Env,
        node: &Node,
    ) -> Option<EvidenceSite> {
        use super::super::super::{K, expressions, one, plain_identifier};
        let head = match node.kind() {
            K::IdentifierExpression => node.clone(),
            K::OperatorChain | K::ParenthesizedExpression => {
                let chain = if node.kind() == K::ParenthesizedExpression {
                    one(node, K::OperatorChain).ok()?
                } else {
                    node.clone()
                };
                let head = expressions::strip(&chain).ok()?.first_child()?;
                if head.kind() != K::IdentifierExpression || head.next_sibling().is_some() {
                    return None;
                }
                head
            }
            _ => return None,
        };
        env.get(plain_identifier(&head)?)
            .is_none()
            .then(|| self.evidence_site(&head))
    }

    pub(in super::super) fn evidence_site(&self, site: &Node) -> EvidenceSite {
        EvidenceSite {
            site: site.clone(),
            parent: self.active,
        }
    }

    pub(in super::super) fn enter_function(
        &mut self,
        owner: &Node,
        site: &Node,
        first: Option<EvidenceSite>,
    ) {
        // A sequence of ordinary arguments has just one head. Keep a
        // separate address only when application crossed a boundary.
        if let Some(first) = first
            && (first.parent != self.active
                || (first.site != *site && first.site.parent() != site.parent()))
        {
            self.facts
                .evidence_sites
                .insert(self.facts.visits.len(), first);
        }
        self.enter(owner, site, false);
    }

    // Parent indices precede children, including descending instances
    // of a prerequisite that call the very same method body.
    pub(in super::super) fn enter(&mut self, owner: &Node, call: &Node, method: bool) {
        self.facts.open.entry(owner.clone()).or_default();
        let parent = self.active.replace(self.facts.visits.len());
        self.facts.visits.push(Visit {
            owner: owner.clone(),
            call: call.clone(),
            parent,
            method,
            invoke: false,
        });
    }

    pub(in super::super) fn reenter(&mut self, body: &Node, tail: bool) {
        let edge = self.facts.open.entry(body.clone()).or_default();
        edge.jump |= tail;
        edge.invoke |= !tail;
        if let Some(i) = self.active {
            self.facts.visits[i].invoke |= !tail;
        }
    }

    pub(in super::super) fn dispatch(&mut self, site: &Node) {
        self.facts.opening.insert(site.clone());
    }

    pub(in super::super) fn returned(&mut self, site: &Node) {
        self.facts.returning.insert(site.clone());
    }
    pub(in super::super) fn scalar(&mut self, site: &Node) {
        self.facts.scalar.insert(site.clone());
    }

    pub(in super::super) fn close_entry(&mut self, body: &Node) {
        self.facts.separate.insert(body.clone());
    }
    pub(in super::super) fn reply(&mut self, body: &Node) {
        self.facts.replies.insert(body.clone());
    }
    pub(in super::super) fn shared_jump(&mut self, body: &Node) {
        self.facts.jumps.insert(body.clone());
    }

    pub(in super::super) fn leave(&mut self) {
        self.active = self.facts.visits[self.active.expect("entered call")].parent;
    }

    pub(in super::super) fn equal_tag(&mut self, key: &str, body: &Node) {
        self.facts.equal_tags.insert(key.into(), body.clone());
    }

    pub(in super::super) fn equal_element(&mut self, key: String, body: Node) {
        self.facts.equal_elements.insert(key, body);
    }

    pub(in super::super) fn error_value(&mut self, parts: &[Node], shape: ErrorValue) {
        if let Some(head) = parts.first().and_then(|n| {
            n.descendants()
                .find(|p| p.kind() == super::K::IdentifierExpression)
        }) {
            self.facts.error_values.insert(head, shape);
        }
    }

    pub(in super::super) fn lifts(&mut self, body: &Node, links: Vec<(String, String)>) {
        self.facts.lifts.insert(body.clone(), links);
    }

    pub(in super::super) fn expression(&mut self, node: &Node, value: &Data) {
        if let Some(reads) = &mut self.local_reads
            && let Some((def, 0)) = value.definition()
            && !def.module_binding
        {
            reads.insert(def.body.clone());
        }
        if let Some((id, kind)) = Container::read(value) {
            self.columns.push((node.clone(), id, kind));
        } else {
            // A different invocation can first produce a scalar and
            // only later a typed column, or the other way around.
            self.other_results.push(node.clone());
        }
    }

    pub(in super::super) fn first_actual(
        &mut self,
        site: &Node,
        optional: bool,
        record: Option<bool>,
    ) {
        use Insertion::*;
        let next = match (optional, record) {
            (false, _) => Ordinary,
            (true, Some(false)) => Empty,
            (true, Some(true)) => Explicit,
            (true, None) => Strict,
        };
        let old = self.facts.calls.entry(site.clone()).or_insert(next);
        *old = match (*old, next) {
            (a, b) if a == b => a,
            (Ordinary | Mixed, _) | (_, Ordinary | Mixed) => Mixed,
            _ => ByValue,
        };
    }

    pub(in super::super) fn numeric(
        &mut self,
        body: &Node,
        plan: &super::super::rows::arithmetic::Plan,
    ) {
        self.facts
            .numeric
            .entry(body.clone())
            .or_insert_with(|| plan.clone());
    }

    pub(in super::super) fn assignment(&mut self, site: &Node, base: Option<Base>) {
        let value = base.filter(|b| matches!(b, Base::Float | Base::Rat));
        let old = self
            .facts
            .assignments
            .entry(site.clone())
            .or_insert(Ok(value));
        if *old != Ok(value) {
            *old = Err(());
        }
    }

    pub(in super::super) fn rule(&mut self, site: &Node, parser: &Data) {
        let target = if let Data::Parser(rule) = parser {
            Some(rule.clone())
        } else {
            None
        };
        let old = self
            .facts
            .rules
            .entry(site.clone())
            .or_insert_with(|| target.clone());
        if *old != target {
            *old = None
        }
    }

    // Each composed Prelude use has its own method and width
    // decisions. Reuse its syntax only across visits to that same use.
    pub(in super::super) fn infix_body(&mut self, site: &Node, body: &Node) -> Node {
        // Only the checked pair of lambdas over a flat chain gets here.
        fn copy(g: &rowan::GreenNodeData) -> rowan::GreenNode {
            use rowan::NodeOrToken;
            rowan::GreenNode::new(
                g.kind(),
                g.children().map(|c| match c {
                    NodeOrToken::Node(n) => NodeOrToken::Node(copy(n)),
                    NodeOrToken::Token(t) => NodeOrToken::Token(t.to_owned()),
                }),
            )
        }
        self.facts
            .infix_bodies
            .entry(site.clone())
            .or_insert_with(|| Node::new_root(copy(&body.green())))
            .clone()
    }

    pub(in super::super) fn operator(&mut self, site: &Node, pos: u32, target: Option<Node>) {
        let selection = target.map_or(Selection::Other, Selection::Method);
        let old = self
            .facts
            .operators
            .entry((site.clone(), pos))
            .or_insert_with(|| selection.clone());
        if *old != selection {
            *old = Selection::Mixed;
        }
    }

    pub(in super::super) fn method(&mut self, site: &Node, body: &super::super::attached::Body) {
        self.select(site, Selection::Method(body.expr.clone()));
        self.method_signature(body);
    }

    // The default say is lowered at its caller. Its private .show node
    // is shared by every call, including calls on unrelated receivers.
    // Methods.record_targets applies to each caller independently.
    pub(in super::super) fn display(
        &mut self,
        site: &Node,
        console: bool,
        body: Option<&super::super::attached::Body>,
    ) {
        let selected = if let Some(body) = body {
            self.method_signature(body);
            Selection::Method(body.expr.clone())
        } else {
            Selection::Other
        };
        let caller = if console && let Some(i) = self.active {
            &self.facts.visits[i].call
        } else {
            site
        };
        let old = self
            .facts
            .displays
            .entry(caller.clone())
            .or_insert_with(|| selected.clone());
        if *old != selected {
            *old = Selection::Mixed;
        }
    }

    fn method_signature(&mut self, body: &super::super::attached::Body) {
        use super::super::attached::{Column, Output};
        self.facts
            .signatures
            .entry(body.expr.clone())
            .or_insert_with(|| Signature {
                ordinary: body.ordinary.clone(),
                pair: body.second.is_some(),
                output: match body.output {
                    Output::Direct(Column::Fixed(b @ (Base::Float | Base::Rat))) => Some(b),
                    _ => None,
                },
            });
    }

    pub(in super::super) fn dynamic_traversal(&mut self, site: &Node) {
        self.facts
            .dynamic_traversal
            .get_or_insert_with(|| site.clone());
    }

    pub(in super::super) fn custom_read(&mut self, site: &Node) {
        self.facts.custom_reads.insert(site.clone());
    }

    pub(in super::super) fn custom_write(&mut self, site: &Node) {
        self.facts.custom_writes.insert(site.clone());
    }

    pub(in super::super) fn reference(&mut self, arg: &Node) {
        self.facts.reference_args.insert(arg.clone());
    }

    // The source row checker can also write these two tables.
    pub(in super::super) fn empty_header_evidence(&self) -> bool {
        self.facts.selections.is_empty() && self.facts.numeric.is_empty()
    }

    pub(in super::super) fn select(&mut self, site: &Node, selection: Selection) {
        // A dictionary is usable only if every visit identifies the same
        // enclosing definition and each call selects a unique method.
        // Never re-enable a site that has lost that information.
        if !self.facts.selections.contains_key(site) || self.facts.methods.contains_key(site) {
            // Even two empty lists may select different operations.
            // Carry the resolved index method at each call, as for
            // user-defined dictionaries, without inspecting values.
            if (matches!(selection, Selection::Method(_))
                || site.kind() == K::IndexTail
                    && matches!(selection, Selection::Default(_) | Selection::Other))
                && let Some(call) = self.facts.enclosing_visit(self.active, site, |_| true)
            {
                let owner = &self.facts.visits[call].owner;
                let uses = self
                    .facts
                    .methods
                    .entry(site.clone())
                    .or_insert_with(|| MethodUses {
                        owner: owner.clone(),
                        calls: FxHashMap::default(),
                    });
                if uses.owner != *owner
                    || uses.calls.entry(call).or_insert_with(|| selection.clone()) != &selection
                {
                    self.facts.methods.remove(site);
                }
            } else {
                self.facts.methods.remove(site);
            }
        }
        let old = self
            .facts
            .selections
            .entry(site.clone())
            .or_insert_with(|| selection.clone());
        if *old != selection {
            *old = Selection::Mixed;
        }
    }

    // A site holds one conversion of its whole value, applied to every
    // value which arrives there. None stands for any other combination.
    fn cast_site(&self, site: &Node) -> Node {
        match &self.cast_result {
            Some((call, body)) if call == site => body.clone(),
            _ => site.clone(),
        }
    }

    pub(in super::super) fn cast(
        &mut self,
        site: &Node,
        path: Option<&[super::super::casts::Step]>,
    ) {
        let site = self.cast_site(site);
        let body = path.filter(|_| !self.uncast.contains(&site)).map(|steps| {
            steps
                .iter()
                .map(|step| step.rule.body.clone())
                .collect::<Box<[_]>>()
        });
        let old = self.facts.casts.entry(site).or_insert_with(|| body.clone());
        if *old != body {
            *old = None;
        }
    }

    pub(in super::super) fn uncast(&mut self, site: &Node) {
        let site = self.cast_site(site);
        self.uncast.insert(site.clone());
        if let Some(old) = self.facts.casts.get_mut(&site) {
            *old = None;
        }
    }

    pub(in super::super) fn finish(d: &mut Driver<'_>) -> Self {
        let mut capture = *d.cps.take().expect("checked source inspection");
        let facts = &mut capture.facts;
        facts.chains = d.chains.finish();
        facts.flow = d.loops.is_some();
        for v in &facts.visits {
            if v.invoke {
                facts
                    .targets
                    .entry(v.call.clone())
                    .or_default()
                    .insert(v.owner.clone());
                facts.returning.insert(v.call.clone());
            }
        }
        for v in &facts.visits {
            if !v.invoke {
                facts.returning.remove(&v.call);
                if let Some(targets) = facts.targets.get_mut(&v.call) {
                    targets.remove(&v.owner);
                }
            }
            facts.scalar.remove(&v.call);
        }
        facts
            .targets
            .retain(|site, targets| !targets.is_empty() && !facts.returning.contains(site));
        facts
            .methods
            .retain(|site, _| facts.selections.get(site) == Some(&Selection::Mixed));
        if d.link.is_some_and(|link| link.nested_scopes()) {
            for f in d.methods.values() {
                if let Some(position) = f.position {
                    facts.companions.insert(f.body.clone(), position);
                }
            }
        }
        facts.companions.extend(d.casts.positions());
        for f in d.globals.names.values().filter_map(Data::row_definition) {
            if let Some(scheme) = f.erased()
                && scheme.args.len() <= 64
            {
                let mut erased = 0;
                for (i, arg) in scheme.args.iter().enumerate() {
                    if arg.live().is_none()
                        && !matches!(scheme.result,poly::Slot::Variable(j) if j==i)
                    {
                        erased |= 1u64 << i;
                    }
                }
                if scheme.entry.get().is_some() {
                    facts.separate.insert(f.body.clone());
                }
                facts.erased.insert(f.body.clone(), erased);
            }
        }
        for (site, insert) in std::mem::take(&mut d.decisions.call_plans) {
            facts.calls.insert(
                site,
                if insert {
                    Insertion::Empty
                } else {
                    Insertion::Ordinary
                },
            );
        }
        facts.buffered = std::mem::take(&mut d.decisions.buffered_plans);
        for (tail, plan) in d.with_plans.get_mut().iter() {
            if let Some(order) = plan.source_order(tail) {
                facts.scopes.insert(tail.clone(), order);
            }
        }
        // An escaping, uncalled function may itself capture another
        // uncalled function. Keep all such definitions together.
        facts.local_reads_open = capture.local_reads.take().is_some_and(|reads| {
            reads
                .iter()
                .all(|body| facts.open.contains_key(body) || facts.separate.contains(body))
        });
        for (item, group) in &d.decisions.local_groups {
            if group.functions.len() > 1 {
                facts.groups.insert(item.clone(), group.components.clone());
            }
        }
        facts.statements = std::mem::take(&mut d.statements);
        facts.scalar_bindings = std::mem::take(&mut d.checked_scalar_bindings);
        facts.types = std::mem::take(&mut d.types);
        facts.float_cells = std::mem::take(&mut d.decisions.float_cells);
        for name in d.shapes.keys() {
            if let Some(fields) = d.attached.traversal_fields(name) {
                facts.traversals.insert(name.clone(), fields);
            }
        }
        facts.layouts = std::mem::take(&mut d.attached.layouts);
        facts.shapes = std::mem::take(&mut d.shapes);
        capture
    }

    pub(in super::super) fn resolve(
        mut self,
        mask: impl Fn(usize) -> Option<crate::recursive::branch::Union>,
    ) -> Facts {
        self.uses.resolve(&mask, &mut self.facts);
        for (site, id, kind) in self.columns {
            // A dense kernel needs one common domain. A general list
            // keeps its per-element tags until its parameter is fixed.
            let tag = match kind {
                Container::Dense => mask(id).and_then(|u| u.canonical().sole_atom()),
                Container::List(_) => self.pins.get(&id).copied(),
            }
            .filter(|t| matches!(t, Base::Rat | Base::Float))
            .map(|t| match kind {
                Container::Dense => Shape::Dense(t),
                Container::List(n) => (0..n).fold(Shape::Number(t), |item, _| {
                    Shape::List(std::sync::Arc::new(item))
                }),
            });
            let old = self
                .facts
                .representations
                .entry(site)
                .or_insert_with(|| tag.clone());
            if *old != tag {
                *old = None;
            }
        }
        // RegisterCalls.common_representation. Process negative
        // observations last to keep the table sparse. Each removes a
        // possible shared cast, never a conversion on an individual call.
        if !self.facts.representations.is_empty() {
            for site in self.other_results {
                self.facts.representations.remove(&site);
            }
        }
        self.facts.formulas = self.formulas.into_inner();
        self.facts
    }
}
