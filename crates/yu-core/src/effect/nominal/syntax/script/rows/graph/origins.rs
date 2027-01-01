//! Diagnostic witnesses only. An upper bound can be explained by a
//! single source only while it equals the demand from that source.
use super::*;

#[derive(Clone, Default)]
pub(super) struct Sites {
    pub(super) direct_demands: Vec<(Id, DemandSite)>,
    pub(super) calls_at: Vec<(Id, Id, Node)>,
    // A closed operator failure can blame the actual argument only
    // when an authored reference arithmetic call owns this carrier.
    pub(super) reference_operator_arguments: PortMap<Node>,
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug, Clone)]
pub(in super::super) struct DemandSite {
    pub(super) bound: Bound,
    kind: OriginKind,
    // The bundled prefix has no external files. Keep its source-free
    // witnesses and decline any demand that belongs to a file revision.
    #[cfg_attr(
        not(target_family = "wasm"),
        serde(with = "super::super::bundled_scheme::absent")
    )]
    source: Option<super::super::super::super::SourceFile>,
    range: std::ops::Range<usize>,
}

#[derive(Clone)]
pub(in super::super) struct BoundFailure {
    expected: DemandSite,
    expression: Node,
    callee: Option<Node>,
    lower: Bound,
}

impl Graph {
    pub fn record_demand(&mut self, id: Id, site: DemandSite) {
        self.origins.edit().direct_demands.push((id, site));
    }

    pub fn demand_site(
        &mut self,
        d: &Driver<'_>,
        id: Id,
        bound: Bound,
        node: &Node,
        kind: OriginKind,
    ) {
        if let Some(site) = DemandSite::new(d, node, kind, bound) {
            self.record_demand(id, site);
        }
    }

    // Some resolved result annotations (unit and quantified signatures)
    // do not have a direct scalar demand site yet. Retain their origin
    // without recording the immediately preceding ordinary annotation twice.
    pub(in super::super) fn result_demand_site(
        &mut self,
        d: &Driver<'_>,
        id: Id,
        bound: Bound,
        node: &Node,
    ) {
        if self
            .origins
            .direct_demands
            .last()
            .is_none_or(|(i, site)| *i != id || site.bound != bound)
        {
            self.demand_site(d, id, bound, node, OriginKind::TypeAnnotation);
        }
    }

    // The first positional edge can be delayed by C-style omission.
    // Keep the syntax only, and require the edge to exist after solving.
    pub fn call_site(&mut self, f: CallTarget, value: Id, tail: &Node) {
        if let Some(arrow) = f.arrow(self) {
            self.origins
                .edit()
                .calls_at
                .push((value, arrow.input, tail.clone()));
        }
    }

    // A mismatch on a direct value-to-parameter edge has a unique
    // argument span. Do not guess across wrappers, joins or more than
    // one call sharing those ports.
    pub(super) fn direct_argument(&self, from: Id, to: Id) -> Option<Node> {
        let mut matches = self
            .origins
            .calls_at
            .iter()
            .filter(|&&(a, b, _)| a == from && b == to);
        let (_, _, tail) = matches.next()?;
        if matches.next().is_some() {
            return None;
        }
        single(tail).ok()
    }

    // A reference is an ordinary nominal receiver, not its stored
    // value. Retain a direct application site only for the arithmetic
    // fallback already chosen by the method resolver. The nominal
    // reference may be either operand. Do not infer a site for aliases
    // of a method, another call's argument, or implicit applications.
    // Index once per settled arithmetic wave, and only on graphs with
    // a known reference. Multiple calls to one input cannot identify a
    // unique authored argument.
    pub(in super::super) fn reference_operator_calls(
        &self,
        solved: &Self,
    ) -> PortMap<Option<(Id, Node)>> {
        let mut calls = PortMap::default();
        if !solved
            .variants
            .values()
            .any(|(head, _)| head.owner == Nominal::Reference)
        {
            return calls;
        }
        for (actual, formal, tail) in &self.origins.calls_at {
            calls
                .entry(*formal)
                .and_modify(|entry| *entry = None)
                .or_insert_with(|| Some((*actual, tail.clone())));
        }
        calls
    }

    pub(super) fn reference_operator_argument(
        receiver: Id,
        formal: Id,
        member: &Node,
        solved: &Self,
        calls: &PortMap<Option<(Id, Node)>>,
    ) -> Option<Node> {
        if member.kind() != K::FieldTail {
            return None;
        }
        let tail = member.next_sibling()?;
        if !matches!(
            tail.kind(),
            K::MlArgument | K::CallTail | K::ColonApplicationTail
        ) {
            return None;
        }
        let (actual, written) = calls.get(&formal)?.as_ref()?;
        if *written != tail || !(solved.is_reference(receiver) || solved.is_reference(*actual)) {
            return None;
        }
        // Retain the whole authored tail: lowering already locates a
        // diagnostic on (x), (), or : x, including the delimiters.
        if tail.kind() == K::CallTail {
            let args = apply::Arguments::read(&tail).ok()?;
            if args.named_end != 0 || args.items.len() > 1 {
                return None;
            }
        } else {
            single(&tail).ok()?;
        }
        Some(tail)
    }

    // A failure must be tied to this carrier, not any reference-shaped
    // value elsewhere in the same graph. Keep stronger diagnostics.
    pub(super) fn blame_reference_operator(&mut self, carrier: Id) {
        if self
            .product_bounds
            .get(&carrier)
            .is_some_and(|sources| sources.iter().any(|&source| self.is_reference(source)))
            && let Some(argument) = self.origins.reference_operator_arguments.get(&carrier)
        {
            self.reference_operator_error = Some(argument.clone());
        }
    }

    // Only the generic closed-root type mismatch may become more
    // precise. Selection, product, effect and origin-rich diagnostics
    // remain authoritative. Do not retarget SCC or nested-body errors.
    pub(in super::super) fn narrow_reference_operator(
        &self,
        root: &Node,
        mut issue: Diagnostic,
    ) -> Diagnostic {
        if matches!(issue.cause, Cause::InconsistentTypes)
            && issue.shape.is_none()
            && issue.origins.is_none()
            && let Some(argument) = &self.reference_operator_error
            && argument.ancestors().any(|n| &n == root)
            && super::super::super::super::yumark::command_site(argument).is_none()
            && let Some(range) = super::super::super::super::origin_range(argument)
        {
            issue.range = range;
        }
        issue
    }

    // The solver has already met all upper bounds. Follow the same
    // incoming edges, once per port, before annotation cuts disappear.
    pub(super) fn trace_demands(&mut self) {
        let mut work = VecDeque::new();
        for (i, site) in &self.origins.direct_demands {
            if self.ports[*i].upper == Some(site.bound)
                && let std::collections::hash_map::Entry::Vacant(slot) = self.demands.entry(*i)
            {
                slot.insert(site.clone());
                work.push_back(*i);
            }
        }
        while let Some(to) = work.pop_front() {
            let site = self.demands[&to].clone();
            if self.ports[to].upper != Some(site.bound) {
                continue;
            }
            for &from in &self.before[to] {
                if self.ports[from].upper == Some(site.bound)
                    && let std::collections::hash_map::Entry::Vacant(slot) =
                        self.demands.entry(from)
                {
                    slot.insert(site.clone());
                    work.push_back(from);
                }
            }
        }
    }

    // §4.6. An effect is the reason for a failed solve only when every
    // other bound holds. An open row can get its effect from a variable,
    // which has no name to report.
    pub(super) fn undeclared_effect(&self) -> Option<Operation> {
        if !self.check_row_scopes()
            || !self.pure_rows.iter().all(|&r| self.covered(r, &[]))
            || !self.capped_ports().all(|(_, p)| p.accepts_lower())
        {
            return None;
        }
        // A failure of a reopened field type is an incompatible
        // argument. Only a declaration in this body can be missing
        // an operation from the row it declared.
        self.pure_rows
            .iter()
            .filter(|r| !self.stored_rows.get(r).is_some_and(|bound| bound.reopened))
            .flat_map(|&r| self.visible(r))
            .next()
            .cloned()
    }

    pub(super) fn bound_failure(&self, id: Id) -> Option<Box<BoundFailure>> {
        let lower = self.ports[id].lower;
        let expression = self.dispatch.producer(id)?.clone();
        // The meet can be stricter than any one source. Starting only
        // at demands which reject this lower bound, follow the very same
        // edges as propagation, stopping when we reach the failed port.
        let mut work: VecDeque<_> = self
            .origins
            .direct_demands
            .iter()
            .filter(|(_, site)| lower.meet(site.bound) != lower)
            .map(|(i, site)| (*i, (*i, site), None))
            .collect();
        let mut seen = HashSet::new();
        let ((required, expected), next) = loop {
            let (i, site, next) = work.pop_front()?;
            if i == id {
                break (site, next);
            }
            if seen.insert(i) {
                work.extend(self.before[i].iter().map(|&from| (from, site, Some(i))));
            }
        };
        // Only blame a callee if its own input imposed this demand.
        // For "my n: int = id true" the constraint comes from n.
        let callee = next
            .filter(|&input| input == required)
            .and_then(|input| {
                self.origins
                    .calls_at
                    .iter()
                    .find(|(arg, param, _)| *arg == id && *param == input)
            })
            .and_then(|(_, _, tail)| tail.prev_sibling())
            .filter(|node| node.kind() == K::IdentifierExpression);
        Some(Box::new(BoundFailure {
            callee,
            expected: expected.clone(),
            expression,
            lower,
        }))
    }

    pub fn explain(&self, d: &Driver<'_>, mut error: Diagnostic) -> Diagnostic {
        if let Some(op) = &self.undeclared {
            error.cause = d.undeclared(op);
        }
        if let Some(failure) = &self.failed_bound
            && let Some(actual) = DemandSite::new(
                d,
                &failure.expression,
                OriginKind::Expression,
                failure.lower,
            )
        {
            error.origins = Some(Box::new(TypeOrigins {
                callee: failure.callee.as_ref().and_then(|node| {
                    DemandSite::new(d, node, OriginKind::Expression, failure.expected.bound)
                        .map(|s| s.render())
                }),
                expected: failure.expected.render(),
                actual: actual.render(),
            }));
        }
        error
    }
}

impl DemandSite {
    pub(in super::super) fn matches_bound(&self, cap: Option<Bound>) -> bool {
        cap == Some(self.bound)
    }

    // Reattach an annotation to this exact file revision on a cache hit.
    // A demand from a different declaration file needs a separate identity.
    #[cfg(not(target_family = "wasm"))]
    pub(in super::super) fn annotation(
        &self,
        source: Option<&super::super::super::super::SourceFile>,
    ) -> Option<(Bound, std::ops::Range<usize>)> {
        let Self {
            bound,
            kind: OriginKind::TypeAnnotation,
            source: file,
            range,
        } = self
        else {
            return None;
        };
        (file.as_ref() == source).then(|| (*bound, range.clone()))
    }

    #[cfg(not(target_family = "wasm"))]
    pub(in super::super) fn from_annotation(
        source: Option<&super::super::super::super::SourceFile>,
        bound: Bound,
        range: std::ops::Range<usize>,
    ) -> Option<Self> {
        if range.is_empty() || range.end > u32::MAX as usize {
            return None;
        }
        if let Some(file) = source {
            file.text().get(range.clone())?;
        }
        Some(Self {
            source: source.cloned(),
            bound,
            range,
            kind: OriginKind::TypeAnnotation,
        })
    }

    fn render(&self) -> TypeOrigin {
        TypeOrigin {
            source: self.source.clone(),
            range: self.range.clone(),
            kind: self.kind,
            ty: self.bound.to_string(),
        }
    }

    pub(in super::super) fn new(
        d: &Driver<'_>,
        node: &Node,
        kind: OriginKind,
        bound: Bound,
    ) -> Option<Self> {
        let source = d.link?.source_of(node)?;
        Some(Self {
            source,
            range: super::super::super::super::origin_range(node)?,
            kind,
            bound,
        })
    }
}

// A concrete non-function used as the callee supplies both witnesses.
// Multiple shape conflicts cannot identify a unique offending call.
pub(super) fn application(
    d: &Driver<'_>,
    node: &Node,
    shape: &ShapeMismatch,
) -> Option<Box<TypeOrigins>> {
    let site = DemandSite::new(d, node, OriginKind::Expression, Bound::NEVER)?;
    let actual = TypeOrigin {
        source: site.source,
        range: site.range,
        kind: site.kind,
        ty: shape.actual.clone(),
    };
    let expected = TypeOrigin {
        kind: OriginKind::Requirement,
        ty: shape.required.clone(),
        ..actual.clone()
    };
    Some(Box::new(TypeOrigins {
        expected,
        actual,
        callee: None,
    }))
}

// Only actual lambda producers and the written result annotation supply
// these locations. Inferred arrow skeletons are not expression evidence.
pub(super) fn closure_result(
    d: &Driver<'_>,
    expression: &Node,
    expected: &DemandSite,
) -> Option<Box<TypeOrigins>> {
    let actual = TypeOrigin {
        source: d.link?.source_of(expression)?,
        range: super::super::super::super::origin_range(expression)?,
        kind: OriginKind::Expression,
        ty: "function".into(),
    };
    Some(Box::new(TypeOrigins {
        expected: expected.render(),
        actual,
        callee: None,
    }))
}

#[cfg(test)]
#[test]
fn omitted_record_keeps_the_source_of_a_failed_argument_without_copying_dispatch() {
    let text: Arc<str> = "1".into();
    let header = Arc::new(yu_syntax::scan_header(text.clone()));
    let parsed = yu_syntax::parse_file(text, header, Arc::default());
    let site = Node::new_root(parsed.green().clone());
    let mut live = Graph::default();
    let row = live.row();
    let now = live.row();
    let domain = live.port();
    live.product(domain, Product::new(), false);
    let input = live.port();
    let out = live.port();
    let body = live.arrow(input, out, row);
    let callee = live.arrow(domain, body, row);
    let value = live.literal(Bound::scalar(Base::Int));
    live.expression_site(value, &site);
    let wanted = Bound::scalar(Base::Str);
    live.require(input, wanted);
    live.record_demand(
        input,
        DemandSite {
            bound: wanted,
            kind: OriginKind::TypeAnnotation,
            source: None,
            range: 0..1,
        },
    );
    let result = live.port();
    live.pending_calls.push(defaults::Pending {
        site: site.clone(),
        input: domain,
        callee: callee.into(),
        block_draws: Vec::new(),
        args: vec![(value, None, site.clone())],
        now,
        result,
    });

    let mut decision = live.decision_probe();
    let mut full = live.probe();
    assert_eq!(full.solve(), Some(false));
    assert_eq!(decision.solve(), Some(false));
    assert_eq!(full.plans, vec![(site.clone(), true)]);
    assert!(decision.plans.is_empty());
    assert!(std::ptr::eq(&*decision.dispatch, &*live.dispatch));
    assert!(!std::ptr::eq(&*full.dispatch, &*live.dispatch));
    for g in [&full, &decision] {
        let failure = g.failed_bound.as_ref().unwrap();
        assert_eq!(failure.expression, site);
        assert_eq!(failure.lower, Bound::scalar(Base::Int));
        assert_eq!(failure.expected.annotation(None), Some((wanted, 0..1)));
        assert!(failure.callee.is_none());
    }
}
