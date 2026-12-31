//! PendingOutputs. A nested premise must suspend on the same
//! outstanding projections as a top-level dictionary key.
use super::*;

pub(in super::super) struct Wave<'a> {
    pub(in super::super) graph: &'a Graph,
    pub(in super::super) reads: &'a Reads,
}

impl Wave<'_> {
    fn range(&self, input: Id) -> Result<outputs::Reading, Selection> {
        if !self.graph.leaf(input) {
            return Err(Selection::Conflict);
        }
        // A child returning a type parameter is an arbitrary
        // producer too. An independent literal cannot fix it.
        let (r, rigid) = self.graph.output_range(input, self.reads)?;
        if rigid.is_some() {
            return Err(Selection::Open);
        }
        Ok(r)
    }
}

impl Inputs<Id> for Wave<'_> {
    fn cached(&self, owner: usize, role: u64, key: InputKey) -> Option<Answer<Id>> {
        self.graph.evidence.as_ref()?.get(owner, role, key)
    }
    fn remember(&self, owner: usize, role: u64, key: InputKey, answer: &Answer<Id>) {
        if let Some(cache) = &self.graph.evidence {
            cache.insert(owner, role, key, answer);
        }
    }
    fn identity(&self, input: Id) -> usize {
        input
    }
    fn nominal(&self, input: Id) -> Option<(usize, usize)> {
        self.graph.nominal(input)
    }
    fn lookup(&self, input: Id, role: u64, key: InputKey) -> Result<Found<'_, Id>, Selection> {
        if let Some((head, _)) = self.graph.variants.get(&input) {
            if matches!(key, InputKey::Rigid(_)) {
                return Err(Selection::Open);
            }
            let layout = head.layout.as_ref().ok_or(Selection::Missing)?;
            return Ok(Found::Rule(layout.dictionary(role, key)?));
        }
        if let Some(answer) = self.graph.assumed_at(input, role, key, self.reads) {
            return Ok(Found::Given(answer));
        }
        if !self.graph.leaf(input) {
            return Err(Selection::Missing);
        }
        if let Ok(base) = self.atom(input) {
            return self
                .graph
                .scalar_methods
                .dictionary(base, role, key)
                .map(Found::Rule);
        }
        Err(Selection::Open)
    }
    fn parameter(&self, input: Id, index: usize) -> Result<Id, Selection> {
        self.graph.parameter(input, index)
    }
    fn row_cap(&self, i: usize, k: usize) -> Option<&[Operation]> {
        self.graph
            .assumed
            .limits
            .get(&(i, k))
            .map(|limit| limit.ops.as_ref())
    }
    fn upper_atom(&self, input: Id) -> Result<Base, Selection> {
        let bounds = self.range(input)?;
        self.graph.observed_atom(input, bounds.greatest)
    }
    fn atom(&self, input: Id) -> Result<Base, Selection> {
        let bounds = self.range(input)?;
        self.graph
            .observed_atom(input, bounds.exact().ok_or(Selection::Open)?)
    }
}
