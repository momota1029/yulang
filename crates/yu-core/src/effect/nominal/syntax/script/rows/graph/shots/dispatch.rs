//! §5.2, ScriptGuardDispatch. One lookup sees a single operation.
//! It can evaluate a prefix of tests but at most one selected body.
//! If no clause wins, an outer handler can resume the same action.
use super::*;
use std::collections::BTreeMap;

#[derive(Clone)]
pub(in super::super::super) struct ClausePath {
    pub key: Key,
    pub attempt: Option<Id>,
    pub body: Id,
    pub test_k: Option<Id>,
    pub body_k: Option<Id>,
    pub total: bool,
}

#[derive(Clone)]
pub(super) struct Dispatch {
    pub join: Id,
    pub clauses: Vec<ClausePath>,
    pub entries: Vec<(Key, Id)>,
}

impl Dispatch {
    pub fn key(&self, raw: Id) -> Option<Key> {
        self.clauses
            .iter()
            .find_map(|c| (c.test_k == Some(raw) || c.body_k == Some(raw)).then_some(c.key))
    }

    pub fn compile(g: &mut Graph, out: Id, clauses: Vec<ClausePath>) -> Option<Self> {
        if clauses.is_empty() {
            return None;
        }
        let join = g.choice(out);
        // Keep all alternatives visible, even those following a total
        // pattern. Only the multiplicity analysis uses the choice edges.
        let entries = if let [c] = clauses.as_slice() {
            vec![(c.key, c.prepend(g, None))]
        } else {
            let mut tails = BTreeMap::new();
            for c in clauses.iter().rev() {
                let next = tails.get(&c.key).copied();
                tails.insert(c.key, c.prepend(g, next));
            }
            tails.into_iter().collect()
        };
        for &(_, row) in &entries {
            g.include(row, join);
        }
        Some(Self {
            join,
            clauses,
            entries,
        })
    }

    // A guard that resumes k before failing shares its shot budget
    // with the remaining search. Missing the whole table costs one
    // potential shot. A total clause ends the search for its key.
    pub fn multiple(&self, hits: &HashSet<Id>, multi: &mut Vec<Key>) {
        if !self
            .clauses
            .iter()
            .any(|c| c.test_k.is_some_and(|r| hits.contains(&r)))
        {
            return;
        }
        let mut resumes = HashMap::new();
        for c in self.clauses.iter().rev() {
            let tail = resumes.entry(c.key).or_insert(true);
            let body = c.body_k.is_some_and(|r| hits.contains(&r));
            let guard = c.test_k.is_some_and(|r| hits.contains(&r));
            let selected = body || (!c.total && *tail);
            if guard && selected {
                multi.push(c.key);
            }
            *tail = guard || selected;
        }
    }
}

impl ClausePath {
    fn prepend(&self, g: &mut Graph, rest: Option<Id>) -> Id {
        // limit = attempt + max(body, rest). Pattern failure can
        // bypass the guard, which can only lower the actual cost.
        let selected = if let Some(next) = rest {
            let choice = g.row();
            g.choices.insert(choice);
            g.include(self.body, choice);
            g.include(next, choice);
            choice
        } else {
            self.body
        };
        if let Some(test) = self.attempt {
            let part = g.row();
            g.include(test, part);
            g.include(selected, part);
            part
        } else {
            selected
        }
    }
}
