//! §§3.3, 3b.3. Store the fallback as an open connection between two
//! thunks. Its result and its immediate row travel together. A partial
//! application pays the row at the stage that binds the record.
use super::*;

#[derive(Debug)]
pub(super) struct Layout {
    pub id: Id,
    pub optional: std::collections::BTreeSet<Field>,
    pub auto: bool,
    pub sources: Vec<Origin>,
    pub spread: Option<Box<product::Spread<Ty>>>,
    pub open: bool,
}

#[derive(Debug)]
pub(super) enum Origin {
    Parameter(Id),
    Literal(Ty),
}

#[derive(Clone, Debug)]
pub(super) struct Choice<T> {
    // None: some path definitely lacks the field. An empty disjunction
    // means every path supplies it. Otherwise retain the open sources.
    pub missing: Option<Vec<(Id, Field)>>,
    pub from: T,
    pub to: T,
}

#[derive(Debug)]
pub(super) struct Template {
    pub body: Ty,
    pub defaults: Vec<Choice<Ty>>,
}

#[derive(Clone)]
pub(super) struct Pending {
    pub callee: Id,
    pub args: Vec<(Id, Option<Id>)>,
    pub now: Id,
    pub result: Id,
}

impl Template {
    pub fn instantiate(&self, g: &mut Graph, instance: &mut Instance) -> Id {
        instance.preserve_boundary = true;
        let root = instance.open(g, &self.body, true);
        instance.preserve_boundary = false;
        g.boundaries.push(root);
        let mut edges = Vec::with_capacity(self.defaults.len());
        for link in &self.defaults {
            let from = instance.open(g, &link.from, true);
            let to = instance.open(g, &link.to, false);
            // The open definition imposed this demand on both payloads.
            // Recheck the fallback even when a supplied field wins here.
            // Its type and latent rows must not enter the selected result.
            if link.missing.is_some() && matches!(link.to, Ty::Product(..) | Ty::Input(_, Some(_)))
            {
                let check = Instance::default().open(g, &link.to, false);
                g.flow(from, check);
            }
            edges.push((from, to));
        }
        for (link, (from, to)) in self.defaults.iter().zip(edges) {
            let missing = link.missing.as_ref().and_then(|refs| {
                refs.iter()
                    .map(|(id, k)| Some((*instance.records.get(id)?, k.clone())))
                    .collect::<Option<Vec<_>>>()
            });
            if missing.is_none() {
                g.flow(from, to);
            } else {
                g.defaults.push(Choice { missing, from, to });
            }
        }
        root
    }
}

impl Graph {
    pub fn positions(
        &mut self,
        mut f: Id,
        args: Vec<(Id, Option<Id>)>,
        now: Id,
        insert: bool,
    ) -> Id {
        if insert {
            let empty = self.port();
            self.product(empty, Product::new(), true);
            f = self.call(f, empty, None, now);
        }
        for (value, row) in args {
            f = self.call(f, value, row, now);
        }
        f
    }

    pub fn or_else(
        &mut self,
        record: Id,
        key: Field,
        supplied: Id,
        fallback: Id,
        conditional_row: Option<(Id, Id)>,
    ) -> Id {
        let result = self.port();
        let (from, to) = if let Some((effects, stage)) = conditional_row {
            let unit = self.literal(Bound::UNIT);
            let from = self.arrow(unit, fallback, effects);
            let row = self.row();
            let input = self.port();
            let to = self.arrow(input, result, row);
            self.include(row, stage);
            (from, to)
        } else {
            (fallback, result)
        };
        let value = self.port();
        self.flow(supplied, value);
        self.flow(result, value);
        self.optional.entry(record).or_default().insert(key.clone());
        self.defaults.push(Choice {
            missing: Some(vec![(record, key)]),
            from,
            to,
        });
        value
    }

    pub fn solve(&mut self) -> Option<bool> {
        let mut pending = std::mem::take(&mut self.pending_calls);
        while !pending.is_empty() {
            let mut probe = self.clone();
            if !probe.solve_defaults()? {
                return Some(false);
            }
            let count = pending.len();
            let mut later = Vec::new();
            for call in pending {
                if let Some(record) = probe.record_kind(call.args[0].0) {
                    let out = self.positions(call.callee, call.args, call.now, !record);
                    self.flow(out, call.result);
                } else {
                    later.push(call);
                }
            }
            if count == later.len() {
                return None;
            }
            pending = later;
        }
        self.solve_defaults()
    }

    fn solve_defaults(&mut self) -> Option<bool> {
        if self.defaults.is_empty() {
            return self.solve_inner();
        }
        // First project the constraints with the conditional edges cut.
        // Width computes the remaining sources of possible absence.
        let mut open = self.clone();
        if !open.solve_inner()? {
            return Some(false);
        }
        open.defaults
            .retain(|d| !d.missing.as_ref().is_some_and(Vec::is_empty));
        if open.defaults.is_empty() {
            *self = open;
            return Some(true);
        }
        self.defaults.clear();
        // {..r, child: s} has lower bound r.child | s. A product
        // lower alone cannot turn the optional input into a product.
        for link in &open.defaults {
            self.include_default(&open, link);
        }
        if open.defaults.iter().any(|d| d.missing.is_some()) {
            self.template = Some(Box::new(open));
        }
        self.solve_inner()
    }
}
