//! §5.4. When a handler passes functions between different contracts,
//! a slot can see the same closure both before and after a denial.
//! Intern (original argument, accumulated grant, value checks) once.
//! Every reinstallation selects one of these immutable closures.
use super::*;
use crate::recursive::branch::handlers::Closing;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[cfg(test)]
mod trace;

type CheckPair = (Option<Endpoint>, Option<Endpoint>, casts::Module);
type Cases = Rc<[(usize, usize)]>;

#[derive(Default)]
pub(in super::super) struct Transfers {
    targets: HashMap<usize, Target>,
}

struct Target {
    #[cfg(test)]
    samples: BTreeMap<usize, crate::recursive::branch::handlers::observations::SelectTrace>,
    grant: Option<Mask>,
    recursive_grant: Option<Mask>,
    check: Option<CheckPair>,
    // Source closure table -> (source tag, prepacked destination value).
    incoming: HashMap<usize, Cases>,
}

impl Effects {
    pub(in super::super) fn routed(&self, slot: usize) -> bool {
        self.callbacks.targets.contains_key(&self.origin(slot))
    }
}

impl Driver<'_> {
    pub(in super::super) fn route_callbacks(
        &mut self,
        local: &mut Env,
        routes: &[rows::CallbackRoute],
        recursive: Option<&mut Vec<(usize, Mask)>>,
        site: &Node,
    ) -> Check<bool> {
        let get = |name: &String| match local.get(name) {
            Some(Data::Callback(f)) => Some(f),
            _ => None,
        };
        let mixed = routes.iter().any(|route| {
            get(&route.name).is_some_and(|dest| {
                route.direct.iter().any(|name| {
                    get(name).is_some_and(|src| !dest.interchangeable(src, local, &self.effects))
                })
            })
        });
        // Recursive targets always use Select, even for equal grants.
        // A handler can instead share its precomputed capture layouts.
        if !mixed && recursive.is_none() {
            return Ok(false);
        }
        let mut names = BTreeSet::new();
        for route in routes {
            names.insert(&route.name);
            names.extend(&route.direct);
        }
        let mut ports = Vec::new();
        let mut ids = BTreeMap::new();
        for name in names {
            if let Some(cb) = get(name) {
                ids.insert(name, ports.len());
                ports.push(Input::new(name, cb.clone()));
            }
        }
        for route in routes {
            if let Some(&dest) = ids.get(&route.name) {
                for name in &route.direct {
                    if let Some(&src) = ids.get(name) {
                        ports[src].next.push(dest);
                    }
                }
            }
        }

        let mut plan = Plan::default();
        for (i, p) in ports.iter_mut().enumerate() {
            let seed = plan.intern(i, p.initial.clone(), self, site)?;
            p.seed = seed;
            p.states.insert(seed);
            plan.pending.push_back((i, seed));
        }
        while let Some((i, s)) = plan.pending.pop_front() {
            for idx in 0..ports[i].next.len() {
                let dest = ports[i].next[idx];
                let t = plan.forward(s, &ports[dest], local, self, site)?;
                if ports[dest].states.insert(t) {
                    plan.pending.push_back((dest, t));
                }
                let entry = ports[dest].cases.entry(i).or_default();
                entry.push((plan.items[s].tag, plan.items[t].slot));
            }
        }

        // Install only after every seed has been packed. The prepacked
        // cells precede the action, outside its mutable register window.
        let mut roots = Vec::new();
        for p in &ports {
            let options: Vec<_> = p
                .states
                .iter()
                .map(|&s| Port::Closure(plan.items[s].slot))
                .collect();
            let Port::Closure(root) = self.join_closures(&options, site)? else {
                return Err(unsupported(site));
            };
            self.steps.push(Step::Set {
                to: root,
                from: plan.items[p.seed].slot,
            });
            local.insert(p.name.clone(), Data::Closure(root));
            roots.push(root);
        }
        let tracked = recursive.is_some();
        if let Some(entries) = recursive {
            for item in &plan.items {
                let initial = &ports[item.origin].initial.window.mask;
                if *initial != item.callback.window.mask {
                    entries.push((item.tag, initial.clone()));
                }
            }
        }
        #[cfg(test)]
        let mut traces = trace::observe(&plan, &ports, &roots);
        for (i, p) in ports.into_iter().enumerate() {
            let mut incoming = HashMap::new();
            for (src, mut cases) in p.cases {
                cases.sort_unstable();
                incoming.insert(roots[src], Rc::from(cases));
            }
            let target = Target {
                #[cfg(test)]
                samples: traces.remove(&i).unwrap_or_default(),
                grant: p.initial.window.annotation.clone(),
                recursive_grant: tracked.then(|| p.initial.boundary()),
                check: p.check,
                incoming,
            };
            self.effects.callbacks.targets.insert(roots[i], target);
        }
        Ok(true)
    }

    pub(in super::super) fn route_argument(
        &mut self,
        to: usize,
        value: Data,
        tail_owner: Option<usize>,
        site: &Node,
    ) -> Check<usize> {
        let Data::Callback(cb) = value else {
            return Err(mismatch(site));
        };
        let Data::Closure(from) = cb.callee else {
            return Err(unsupported(site));
        };
        let dest = self.effects.origin(to);
        let src = self.effects.origin(from);
        let target = &self.effects.callbacks.targets[&dest];
        if cb.window.previous.is_some()
            || target.grant != cb.window.annotation
            || cb.checks.as_slice() != target.check.as_slice()
        {
            return Err(unsupported(site));
        }
        let cases = if src == dest {
            None
        } else {
            Some(
                target
                    .incoming
                    .get(&src)
                    .ok_or_else(|| unsupported(site))?
                    .clone(),
            )
        };
        let grant = target.recursive_grant.clone();
        #[cfg(test)]
        let sample = target
            .samples
            .get(&src)
            .cloned()
            .filter(|_| grant.is_some());
        let staged = self.copy_closure(to, site)?;
        match cases {
            None => self.steps.push(Step::Set { to: staged, from }),
            Some(cases) => self.emit_control(Control::Closing(Closing::Select {
                from,
                cases,
                grant,
                tail_owner,
                #[cfg(test)]
                sample,
                to: staged,
            })),
        }
        Ok(staged)
    }
}

struct Input<'a> {
    name: &'a String,
    initial: Rc<Callback>,
    check: Option<CheckPair>,
    next: Vec<usize>,
    seed: usize,
    states: BTreeSet<usize>,
    cases: BTreeMap<usize, Vec<(usize, usize)>>,
}

impl<'a> Input<'a> {
    fn new(name: &'a String, initial: Rc<Callback>) -> Self {
        let check = initial
            .window
            .annotation
            .as_ref()
            .and(initial.checks.last())
            .cloned();
        Self {
            name,
            initial,
            check,
            next: Vec::new(),
            seed: 0,
            states: BTreeSet::new(),
            cases: BTreeMap::new(),
        }
    }
}

struct Item {
    origin: usize,
    callback: Rc<Callback>,
    tag: usize,
    slot: usize,
}

#[derive(Default)]
struct Plan {
    items: Vec<Item>,
    index: BTreeMap<(usize, Mask), Vec<usize>>,
    pending: VecDeque<(usize, usize)>,
}

impl Plan {
    fn intern(
        &mut self,
        origin: usize,
        callback: Rc<Callback>,
        d: &mut Driver<'_>,
        site: &Node,
    ) -> Check<usize> {
        let key = (origin, callback.window.mask.clone());
        let group = self.index.entry(key).or_default();
        if let Some(&id) = group
            .iter()
            .find(|&&i| self.items[i].callback.checks == callback.checks)
        {
            return Ok(id);
        }
        let tag = d.steps.len();
        let Port::Closure(slot) = d.close_value(Data::Callback(callback.clone()), site)? else {
            return Err(unsupported(site));
        };
        let id = self.items.len();
        self.items.push(Item {
            origin,
            callback,
            tag,
            slot,
        });
        group.push(id);
        Ok(id)
    }

    fn forward(
        &mut self,
        s: usize,
        target: &Input<'_>,
        local: &Env,
        d: &mut Driver<'_>,
        site: &Node,
    ) -> Check<usize> {
        let entry = &self.items[s];
        let mut cb = (*entry.callback).clone();
        if let Some((input, output, module)) = target.check.clone() {
            // Inputs and results are checked on opposite sides of
            // the call. A hole on one side adds no check to that side.
            let input = additional(
                input,
                cb.checks.iter().rev().filter_map(|p| p.0.clone()),
                site,
            )?;
            let output = additional(
                output,
                cb.checks.iter().rev().filter_map(|p| p.1.clone()),
                site,
            )?;
            if input.is_some() || output.is_some() {
                cb.checks.push((input, output, module));
            }
        }
        let window = &mut cb.window;
        window.origin.expose(&local.visible, &window.mask);
        // A back edge reuses this parameter window. Narrow both the
        // local permission used on re-entry and the dispatch key.
        let grant = target.initial.boundary();
        window.grant = meet(&window.grant, &grant);
        window.mask = meet(&window.mask, &grant);
        self.intern(entry.origin, Rc::new(cb), d, site)
    }
}

// An identical adjacent check is idempotent. Do not collapse a cycle
// of distinct casts which might convert the value in between.
fn additional(
    ty: Option<Endpoint>,
    mut previous: impl Iterator<Item = Endpoint>,
    site: &Node,
) -> Check<Option<Endpoint>> {
    let Some(t) = &ty else { return Ok(None) };
    if previous.next().as_ref() == Some(t) {
        return Ok(None);
    }
    if previous.any(|v| &v == t) {
        return Err(unsupported(site));
    }
    Ok(ty)
}
