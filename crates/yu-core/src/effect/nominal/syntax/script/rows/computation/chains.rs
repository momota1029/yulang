//! Repeated partial applications can project a separate copy of the
//! same callback suffix for every input. Intern those suffixes within
//! one arrow. The table contains scheme variables, never graph rows.
use super::*;

// Index zero is the result. Each entry refers to an earlier entry,
// so traversing or dropping a long chain does not recurse.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(in super::super) struct Chain {
    head: Id,
    links: Arc<[(Id, Transfer)]>,
}

impl Chain {
    #[cfg(test)]
    pub(super) fn links(&self) -> (Id, &[(Id, Transfer)]) {
        (self.head, &self.links)
    }

    pub(super) fn steps(&self) -> impl Iterator<Item = &Transfer> {
        let mut i = self.head;
        std::iter::from_fn(move || {
            let (next, test) = self.links.get(i.checked_sub(1)?)?;
            i = *next;
            Some(test)
        })
    }
}

#[derive(Default)]
pub(in super::super) struct ChainBuilder {
    ids: HashMap<(Id, Id, Permission), Id>,
    links: Vec<(Id, Transfer)>,
    heads: Vec<(Id, Id)>,
}

impl ChainBuilder {
    // Tests arrive output first. A suffix is identified by its exact
    // continuation, receiver variable and intersected permission.
    pub(in super::super) fn attach<'a>(
        &mut self,
        src: Id,
        mut next: Id,
        path: &[Id],
        mask: &'a Permission,
        suffixes: &mut HashMap<(Id, &'a Permission), Id>,
        test: impl Fn(Id) -> (Id, Permission),
    ) {
        for &site in path {
            let (receiver, mask_here) = test(site);
            let reusable = next != 0;
            next = *self
                .ids
                .entry((next, receiver, mask_here))
                .or_insert_with_key(|key| {
                    self.links
                        .push((next, Transfer::Consume(receiver, key.2.clone())));
                    self.links.len()
                });
            // Single tests keep their original graph representation.
            if reusable {
                suffixes.insert((site, mask), next);
            }
        }
        self.heads.push((src, next));
    }

    pub(in super::super) fn finish(self, plans: &mut HashMap<Id, Box<Plan>>) {
        if self.heads.is_empty() {
            return;
        }
        let links: Arc<[_]> = self.links.into();
        for (src, head) in self.heads {
            plans.insert(
                src,
                Box::new(Plan::Chain(Chain {
                    head,
                    links: links.clone(),
                })),
            );
        }
    }
}

// Projection.share_suffix. Each invocation of open_row has its own
// mapping. Resolve formal receivers through this instance, including
// its captured weak slots. Keep a distinct incoming edge per origin.
#[derive(Default)]
pub(in super::super) struct OpenChains<'a> {
    table: Option<(&'a Arc<[(Id, Transfer)]>, Id, bool)>,
    inputs: Vec<Id>,
    pending: Vec<Id>,
}

impl<'a> OpenChains<'a> {
    pub(in super::super) fn connect(
        &mut self,
        instance: &mut Instance<'_>,
        g: &mut Graph,
        plan: &'a Plan,
        from: Id,
        to: Id,
    ) {
        let chain = match plan {
            Plan::Graph(p) => return instance.replay(g, p, from, to),
            Plan::Chain(c) => c,
        };
        let callback = g.callback_rows.contains(&from);
        if self
            .table
            .is_none_or(|(a, out, cb)| cb != callback || out != to || !Arc::ptr_eq(a, &chain.links))
        {
            self.table = Some((&chain.links, to, callback));
            self.inputs.clear();
            self.inputs.resize(chain.links.len() + 1, Id::MAX);
            self.inputs[0] = to;
        }
        let mut i = chain.head;
        while self.inputs[i] == Id::MAX {
            self.pending.push(i);
            i = chain.links[i - 1].0;
        }
        while let Some(id) = self.pending.pop() {
            let (next, Transfer::Consume(receiver, mask)) = &chain.links[id - 1] else {
                unreachable!()
            };
            let r = g.row();
            let target = instance.tail(g, *receiver);
            let cut = g.consume(r, target, mask.clone(), self.inputs[*next]);
            if callback {
                g.callback_rows.insert(cut);
            }
            self.inputs[id] = r;
        }
        g.include(from, self.inputs[chain.head]);
    }
}
