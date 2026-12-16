//! Diagnostic witnesses only. An upper bound can be explained by a
//! single source only while it equals the demand from that source.
use super::*;

#[derive(Debug, Clone)]
pub(in super::super) struct DemandSite {
    pub(super) bound: Bound,
    kind: OriginKind,
    source: Option<super::super::super::super::SourceFile>,
    range: std::ops::Range<usize>,
}

#[derive(Clone)]
pub(in super::super) struct BoundFailure {
    expected: DemandSite,
    expression: Node,
    lower: Bound,
}

impl Graph {
    pub fn demand_site(
        &mut self,
        d: &Driver<'_>,
        id: Id,
        bound: Bound,
        node: &Node,
        kind: OriginKind,
    ) {
        if let Some(site) = DemandSite::new(d, node, kind, bound) {
            self.direct_demands.push((id, site));
        }
    }

    pub fn producer_site(&mut self, id: Id, node: &Node) {
        if self.ports[id].lower != Bound::NEVER || node.kind() == K::OperatorChain {
            self.expressions.entry(id).or_insert_with(|| node.clone());
        }
    }

    // The solver has already met all upper bounds. Follow the same
    // incoming edges, once per port, before annotation cuts disappear.
    pub(super) fn trace_demands(&mut self) {
        let mut work = VecDeque::new();
        for (i, site) in &self.direct_demands {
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
            for &from in &self.ports[to].before {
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

    pub(super) fn bound_failure(&self, id: Id) -> Option<Box<BoundFailure>> {
        let lower = self.ports[id].lower;
        let expression = self.expressions.get(&id)?.clone();
        // The meet can be stricter than any one source. Starting only
        // at demands which reject this lower bound, follow the very same
        // edges as propagation, stopping when we reach the failed port.
        let mut work: VecDeque<_> = self
            .direct_demands
            .iter()
            .filter(|(_, site)| lower.meet(site.bound) != lower)
            .map(|(i, site)| (*i, site))
            .collect();
        let mut seen = HashSet::new();
        let expected = loop {
            let (i, site) = work.pop_front()?;
            if i == id {
                break site;
            }
            if seen.insert(i) {
                work.extend(self.ports[i].before.iter().map(|&from| (from, site)));
            }
        };
        Some(Box::new(BoundFailure {
            expected: expected.clone(),
            expression,
            lower,
        }))
    }

    pub fn explain(&self, d: &Driver<'_>, mut error: Diagnostic) -> Diagnostic {
        if let Some(failure) = &self.failed_bound
            && let Some(actual) = DemandSite::new(
                d,
                &failure.expression,
                OriginKind::Expression,
                failure.lower,
            )
        {
            error.origins = Some(Box::new(TypeOrigins {
                expected: failure.expected.render(),
                actual: actual.render(),
            }));
        }
        error
    }
}

impl DemandSite {
    fn render(&self) -> TypeOrigin {
        TypeOrigin {
            source: self.source.clone(),
            range: self.range.clone(),
            kind: self.kind,
            ty: self.bound.to_string(),
        }
    }

    fn new(d: &Driver<'_>, node: &Node, kind: OriginKind, bound: Bound) -> Option<Self> {
        let source = d.link?.source_of(node)?;
        let mut tokens = node
            .descendants_with_tokens()
            .filter_map(|e| e.into_token())
            .filter(|t| !super::super::super::super::trivia(t));
        let first = tokens.next()?.text_range();
        let end = tokens.last().map_or(first.end(), |t| t.text_range().end());
        Some(Self {
            source,
            range: usize::from(first.start())..usize::from(end),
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
    Some(Box::new(TypeOrigins { expected, actual }))
}
