//! §5.3. A direct reinstallation covers the evaluation of the reply.
//! Keep its sends in the same action as the raw suffix of k.
use super::*;
use crate::recursive::branch::handlers::visibility;
use std::collections::{BTreeMap, BTreeSet, HashSet};

#[derive(Default)]
pub(super) struct Sites {
    extra: Vec<Occurrence>,
    paths: HashMap<usize, Vec<Path>>,
    shots: Vec<Shot>,
    waiting: HashSet<usize>,
    nested: Vec<Rc<Boundary>>,
}

// The parameter of a declared handler, as crossed by its own action
// and by the replies its arms evaluate inside a reinstallation.
#[derive(Clone)]
pub(super) struct Crossing {
    pub action: usize,
    pub reply: usize,
    pub grant: Rc<Permission>,
}

struct Boundary {
    owner: usize,
    end: usize,
    action: Vec<Occurrence>,
    covered: HashSet<usize>,
    shots: Vec<Shot>,
}

struct Path {
    rest: Rc<[Occurrence]>,
    next: usize,
}

pub(super) struct Shot {
    owner: usize,
    op: usize,
    pc: usize,
    callers: Vec<usize>,
    active: Vec<usize>,
    visible: Visibility,
}

impl Effects {
    // A later arm may add a new way to reach this resumption. Save
    // the visibility at its use, not the environment of that arm.
    pub(super) fn shot(&self, k: &Resumption, env: &Env, pc: usize) -> Shot {
        Shot {
            owner: k.owner,
            op: k.operation,
            pc,
            visible: env.visible.clone(),
            // Earlier enclosing delimiters were already checked at each
            // send. Only the additional frames surrounding this bare shot
            // inherit the resumer's visibility (same interval as Resume).
            callers: self.callers().filter(|&id| id > k.owner).collect(),
            active: self
                .active
                .iter()
                .copied()
                .filter(|&id| id > k.owner)
                .collect(),
        }
    }

    pub(super) fn note_shot(&mut self, k: &Resumption, shot: Shot) {
        for &id in &shot.active {
            self.replies.entry(id).or_default().waiting.insert(k.owner);
        }
        self.replies.entry(k.owner).or_default().shots.push(shot);
    }
}

#[derive(Default)]
pub(in super::super) struct Install {
    pub args: Box<[usize]>,
    pub begin: Option<usize>,
    pub context: Option<Expr>,
}

impl Driver<'_> {
    pub(super) fn reply(
        &mut self,
        env: &Env,
        k: &Resumption,
        actual: Node,
        site: &Node,
    ) -> Check<(Data, Option<usize>)> {
        let mut inside = env.clone();
        let arg = &mut &[actual][..];
        if k.source.is_some() {
            return Ok((self.argument(&mut inside, arg, site)?, None));
        }
        let first = self.steps.len();
        let start = self.effects.sends.len();
        self.steps.push(Step::Jump(first + 1));
        self.effects.active.push(k.owner);
        inside.visible.push(k.owner);
        let value = self.argument(&mut inside, arg, site)?;
        self.effects.active.pop();
        // The new handler sees only the effects of its parameter. A reply
        // which it cannot intercept is evaluated before the installation
        // and never crosses the parameter.
        let crossing = self.effects.boundaries.get(&k.owner).cloned();
        let denied = |effects: &Effects, q: &Occurrence| {
            let parent = effects.catalog.ops[q.operation].mark.parent;
            crossing.as_ref().is_some_and(|c| !c.grant.allows(parent))
        };
        let intercepted = self.effects.sends[start..].iter().any(|q| {
            !q.hidden.contains(&k.owner)
                && !denied(&self.effects, q)
                && k.spec
                    .operations
                    .iter()
                    .any(|(op, _, _)| *op == q.operation)
        });
        let begin = if intercepted {
            let mut extra = self.effects.sends.split_off(start);
            if let Some(c) = &crossing {
                for q in extra.iter_mut().filter(|q| denied(&self.effects, q)) {
                    if !q.hidden.contains(&k.owner) {
                        q.hidden = q.hidden.iter().copied().chain([k.owner]).collect();
                    }
                    q.protected = q.protected.iter().copied().chain([c.reply]).collect();
                }
            }
            let graph = Rc::new(graph::Graph::action(
                first,
                &self.steps,
                &mut extra,
                &self.effects.routes,
            ));
            let sites = self.effects.replies.entry(k.owner).or_default();
            let mut seen = HashSet::new();
            for (op, _, _) in &k.spec.operations {
                if seen.insert(*op)
                    && extra
                        .iter()
                        .any(|q| q.operation == *op && !q.hidden.contains(&k.owner))
                {
                    sites.paths.entry(*op).or_default().push(Path {
                        rest: graph.residual(&extra, *op, k.owner),
                        next: k.operation,
                    });
                }
            }
            sites.extra.extend(extra);
            Some(first)
        } else {
            // Straight-line values have no internal branch targets.
            if self.effects.sends.len() == start
                && self.steps[first + 1..]
                    .iter()
                    .all(|s| matches!(s, Step::Eval(_) | Step::EvalRange { .. } | Step::Set { .. }))
            {
                self.steps.remove(first);
            }
            None
        };
        Ok((value, begin))
    }

    pub(super) fn close_replies(
        &mut self,
        owner: usize,
        spec: &Template,
        action: &mut Vec<Occurrence>,
        suffixes: &HashMap<usize, graph::Suffix>,
        start: usize,
    ) {
        let Some(sites) = self.effects.replies.get_mut(&owner) else {
            return;
        };
        if sites.paths.is_empty() {
            return;
        }
        let extra = std::mem::take(&mut sites.extra);
        let paths = std::mem::take(&mut sites.paths);
        let nested = std::mem::take(&mut sites.nested);
        let mut changes = BTreeMap::new();
        let mut residuals = HashMap::new();
        for shot in &sites.shots {
            if !paths.contains_key(&shot.op) {
                continue;
            }
            let mut row = residuals
                .entry(shot.op)
                .or_insert_with(|| {
                    let mut row = suffixes[&shot.op].bare.to_vec();
                    for q in &mut row {
                        q.pc = 0;
                    }
                    let edges = suffix_paths(shot.op, &paths, suffixes, &mut row);
                    graph::Graph::publish_suffixes(edges, &mut row);
                    row
                })
                .clone();
            shot.project(&self.effects.catalog, &mut self.steps, &mut row);
            changes.insert(shot.pc, row);
        }
        self.effects.route(owner, &extra, spec);
        action.extend(extra);
        action.sort_by_key(|q| q.pc);
        for boundary in nested {
            boundary.update(self, &mut changes);
        }
        if !changes.is_empty() {
            self.effects
                .sends
                .extract_if(start.., |q| changes.contains_key(&q.pc))
                .for_each(drop);
            self.effects.sends.extend(changes.into_values().flatten());
        }
    }

    // A bare shot may itself be the action of another catch. Its full
    // row is only known when all arms of its defining handler are closed.
    pub(super) fn defer_shots(
        &mut self,
        owner: usize,
        action: &[Occurrence],
        end: usize,
        covered: &HashSet<usize>,
    ) {
        let Some(sites) = self.effects.replies.remove(&owner) else {
            return;
        };
        if sites.waiting.is_empty() {
            return;
        }
        let boundary = Rc::new(Boundary {
            owner,
            end,
            action: action.to_vec(),
            covered: covered.clone(),
            shots: sites.shots,
        });
        for outer in sites.waiting {
            if let Some(pending) = self.effects.replies.get_mut(&outer) {
                pending.nested.push(boundary.clone());
            }
        }
    }
}

impl Boundary {
    fn update(&self, d: &mut Driver<'_>, changes: &mut BTreeMap<usize, Vec<Occurrence>>) {
        let range = self.owner..self.end;
        if changes.range(range.clone()).next().is_none() {
            return;
        }
        let mut action: Vec<_> = self
            .action
            .iter()
            .filter(|q| !changes.contains_key(&q.pc))
            .cloned()
            .collect();
        for (_, row) in changes.range_mut(range) {
            d.effects.link_action(self.owner, row);
            action.extend(row.iter().cloned());
            row.retain(|q| !self.covered.contains(&q.operation) || q.hidden.contains(&self.owner));
        }
        let graph = Rc::new(graph::Graph::action(
            self.owner,
            &d.steps[..self.end],
            &mut action,
            &d.effects.routes,
        ));
        let Step::Handler(step) = &d.steps[self.owner] else {
            unreachable!()
        };
        let Control::Enter(h) = step.as_ref() else {
            unreachable!()
        };
        d.effects.routes.entry(self.owner).or_default().capture(
            self.owner,
            &action,
            &h.clauses,
            &self.covered,
        );
        let mut residuals = HashMap::new();
        for shot in &self.shots {
            let mut row = residuals
                .entry(shot.op)
                .or_insert_with(|| graph.residual(&action, shot.op, self.owner))
                .to_vec();
            shot.project(&d.effects.catalog, &mut d.steps, &mut row);
            changes.insert(shot.pc, row);
        }
    }
}

impl Effects {
    // A reply crosses its parameter only as far as its own call. From
    // there on it is work of the arm again. Its later copies, resumed
    // inside another reinstallation, stay protected.
    pub(super) fn leave_reply(&self, owner: usize, row: &mut Vec<Occurrence>) {
        let Some(c) = self.boundaries.get(&owner) else {
            return;
        };
        let own: Vec<_> = row
            .iter()
            .filter(|q| q.protected.contains(&c.reply))
            .cloned()
            .map(|mut q| {
                q.protected = q
                    .protected
                    .iter()
                    .copied()
                    .filter(|&at| at != c.reply)
                    .collect();
                if !q.protected.contains(&c.action) {
                    q.hidden = q.hidden.iter().copied().filter(|&id| id != owner).collect();
                }
                q
            })
            .collect();
        row.extend(own);
    }

    // What a request of this reply meets on both ends of its passage.
    // A protection already in force at the call is not the reply's own.
    // Resume.hidden applies it to exactly the delimiters it covers.
    pub(super) fn passage(
        &self,
        owner: usize,
        between: &[Intervening],
        at: &Visibility,
    ) -> Option<Arc<Passage>> {
        let c = self.boundaries.get(&owner)?;
        let hidden: Arc<[_]> = (0..self.catalog.ops.len())
            .filter(|&op| !c.grant.allows(self.catalog.ops[op].mark.parent))
            .map(|op| (op, owner))
            .collect();
        let outside = std::iter::once(Intervening {
            handler: owner,
            scopes: [c.action].into(),
        })
        .chain(between.iter().map(|f| {
            Intervening {
                handler: f.handler,
                scopes: f
                    .scopes
                    .iter()
                    .copied()
                    .filter(|&id| id != c.reply && !at.guarded(id))
                    .collect(),
            }
        }))
        .collect();
        Some(Arc::new(Passage {
            at: c.reply,
            hidden,
            outside,
        }))
    }
}

impl Shot {
    fn project(&self, catalog: &Catalog, steps: &mut [Step], row: &mut [Occurrence]) {
        let Step::Handler(step) = &mut steps[self.pc] else {
            unreachable!()
        };
        let Control::Resume { hidden, .. } = step.as_mut() else {
            unreachable!()
        };
        *hidden = self.route(catalog, row).into_iter().collect();
    }

    // A reinstalled handler also performs the effects of its own arms.
    // They are not in the row of k, but the same caller restricts them.
    pub(super) fn restrict(&self, catalog: &Catalog, denied: &mut BTreeSet<(usize, usize)>) {
        for &id in self.active.iter().chain(&self.callers) {
            for (op, signature) in catalog.ops.iter().enumerate() {
                if !self.visible.admits(id, signature.mark.parent) {
                    denied.insert((op, id));
                }
            }
        }
    }

    // Only newly installed delimiters see the restrictions of this shot.
    // A restriction at capture belongs only to the individual occurrence.
    // The VM makes this second test on the request crossing the bare frame.
    pub(super) fn route(
        &self,
        catalog: &Catalog,
        row: &mut [Occurrence],
    ) -> BTreeSet<(usize, usize)> {
        let mut denied = BTreeSet::new();
        for q in row {
            q.pc = self.pc;
            let parent = catalog.ops[q.operation].mark.parent;
            let protected = q.hidden.contains(&self.owner);
            for &id in &self.callers {
                if !self.visible.admits(id, parent) {
                    denied.insert((q.operation, id));
                }
            }
            let mut skip = q.hidden.to_vec();
            for &id in &self.active {
                let blocked = !self.visible.admits(id, parent);
                if blocked {
                    denied.insert((q.operation, id));
                }
                if visibility::skip(blocked, protected, || {
                    self.visible.intervening(id).blocks(&q.protected)
                }) && !skip.contains(&id)
                {
                    skip.push(id);
                }
                #[cfg(test)]
                callback::certificate::shot(
                    &self.visible,
                    id,
                    q,
                    parent,
                    protected,
                    skip.contains(&id),
                );
            }
            q.hidden = skip.into();
        }
        denied
    }
}

// For j interrupted inside h (k e), its raw continuation runs the
// strict suffix of e followed by k. Expand each operation once. Edges
// back to an existing vertex preserve cycles without unrolling them.
fn suffix_paths(
    op: usize,
    paths: &HashMap<usize, Vec<Path>>,
    suffixes: &HashMap<usize, graph::Suffix>,
    row: &mut Vec<Occurrence>,
) -> Vec<Vec<usize>> {
    let mut edges = vec![vec![], vec![0]];
    let mut entries = HashMap::from([(op, 1)]);
    let mut pending = vec![op];
    let mut add = |pc, sends: &[Occurrence]| {
        row.extend(sends.iter().cloned().map(|mut q| {
            q.pc = pc;
            q
        }))
    };
    while let Some(source) = pending.pop() {
        let from = entries[&source];
        for path in paths.get(&source).into_iter().flatten() {
            let to = *entries.entry(path.next).or_insert_with(|| {
                let target = edges.len();
                edges.push(vec![target + 1]);
                edges.push(Vec::new());
                add(target + 1, &suffixes[&path.next].bare);
                pending.push(path.next);
                target
            });
            let middle = edges.len();
            edges[from].push(middle);
            edges.push(vec![to]);
            add(middle, &path.rest);
        }
    }
    edges
}
