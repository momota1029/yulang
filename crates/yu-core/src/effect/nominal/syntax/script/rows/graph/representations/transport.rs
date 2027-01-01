//! DispatchTransport. Preserve the meaning of a quantified port when
//! opening a callee. A record field and a callback result can both supply
//! evidence without any corresponding payload being evaluated.

use super::super::super::opening::Values;
use super::*;

impl Flags {
    pub(super) fn encode(least: Bound, cap: Bound) -> Self {
        let lower = least.scalars.downward();
        let exceeds = |b| {
            let atom = Bound::scalar(b);
            cap.join(atom) != atom
        };
        Self::pack(
            lower.contains(Base::Float),
            exceeds(Base::Float),
            lower.contains(Base::Rat),
            exceeds(Base::Rat),
        )
    }
}

#[derive(Clone, Debug)]
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(in super::super::super) struct Links {
    pub(super) root: Id,
    #[cfg_attr(not(target_family = "wasm"), serde(with = "super::image::callee"))]
    pub(super) callee: std::sync::Weak<Cache>,
    // (caller port, variable in the original callee body).
    pub(super) names: Box<[(Id, Id)]>,
}

// Only a specialized call gets a bundle. An uninstantiated scheme
// contains relative port numbers and no caller-specific state.
#[derive(Clone)]
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(in super::super::super::super) struct Arguments {
    #[cfg_attr(not(target_family = "wasm"), serde(with = "super::image::callee"))]
    pub(super) callee: std::sync::Weak<Cache>,
    pub(super) values: Rc<[(Id, Flags)]>,
    #[cfg(test)]
    #[cfg_attr(not(target_family = "wasm"), serde(skip))]
    pub(super) prior: Option<observations::Sent>,
}

impl PartialEq for Arguments {
    fn eq(&self, other: &Self) -> bool {
        self.callee.ptr_eq(&other.callee) && self.values == other.values
    }
}

impl Eq for Arguments {}

// While the outer driver is still alive a weak call may resolve to
// an allocation outside the retained group. Only targets owned by
// the replayed schemes and plans have the same identity in both drivers.
pub(in super::super::super) fn closed_calls<'a>(
    schemes: impl Iterator<Item = &'a Arc<Scheme>> + Clone,
    plans: &Decisions,
) -> bool {
    let bindings = schemes
        .clone()
        .filter_map(|s| s.dispatch.as_deref())
        .chain(plans.lambdas.values().map(Arc::as_ref));
    let owned: rustc_hash::FxHashSet<_> = bindings.clone().map(|b| Arc::as_ptr(&b.cache)).collect();
    let retained = |callee: &std::sync::Weak<Cache>| {
        callee.strong_count() == 0 || owned.contains(&callee.as_ptr())
    };
    bindings
        .flat_map(|b| b.cache.calls.values())
        .chain(schemes.filter_map(|s| s.forwarding.as_deref()))
        .all(|l| retained(&l.callee))
        && plans
            .representation_calls
            .values()
            .all(|a| retained(&a.callee))
}

impl Bindings {
    pub(in super::super::super) fn live_calls(&self) -> usize {
        self.cache.calls.values().filter(|l| l.linked()).count()
    }
}

impl Links {
    // A consumed expression cannot be exported as an alias. Keep
    // this reserved value out of every table indexed by a value port.
    pub(super) const CONSUMED: Id = Id::MAX;

    pub(in super::super::super) fn linked(&self) -> bool {
        self.callee.strong_count() != 0
    }

    pub(super) fn downstream(&self) -> bool {
        self.callee.upgrade().is_some_and(|c| c.has_wide)
    }

    pub(super) fn send(
        &self,
        base: &Table,
        extra: Option<&Incoming>,
        #[cfg(test)] parent: Option<&str>,
    ) -> Option<Arguments> {
        let values = base.transmit(extra, &self.names);
        #[cfg(test)]
        let prior = parent.map(|p| observations::sent(p, &self.names, &values));
        (!values.is_empty()).then(|| Arguments {
            #[cfg(test)]
            prior,
            callee: self.callee.clone(),
            values: values.into(),
        })
    }
}

impl Graph {
    pub(in super::super) fn exported_links(
        &self,
        root: Id,
        mut names: impl FnMut(Id) -> Vec<Id>,
    ) -> Option<Box<Links>> {
        if Some(root) != self.initializer {
            return None;
        }
        let (_, links) = self.dispatch.links.iter().find(|(_, l)| l.root == root)?;
        // DispatchTransport.Models.alias. Project with the public
        // boundary *before* substituting fresh IDs. A negative record
        // field can be presented by an entirely new port at this point.
        let mapped: Box<[_]> = links
            .names
            .iter()
            .flat_map(|&(p, i)| names(p).into_iter().map(move |j| (j, i)))
            .collect();
        (!mapped.is_empty()).then(|| {
            Box::new(Links {
                names: mapped,
                callee: links.callee.clone(),
                root,
            })
        })
    }

    // DispatchTransport.through_alias. A stored alias has a new public
    // interface and fresh variable IDs but still enters the original body.
    pub(in super::super::super) fn rebind_arguments(
        &mut self,
        site: &Node,
        root: CallTarget,
        links: &Links,
        values: &Values,
    ) {
        let names: Box<[_]> = links
            .names
            .iter()
            .filter_map(|&(p, i)| Some((*values.get(&p)?, i)))
            .collect();
        if !names.is_empty() {
            self.dispatch.edit().links.push((
                site.clone(),
                Links {
                    root: root.value().unwrap_or(Links::CONSUMED),
                    names,
                    callee: links.callee.clone(),
                },
            ));
        }
    }

    pub(in super::super::super) fn bind_arguments(
        &mut self,
        site: &Node,
        root: CallTarget,
        bindings: &Bindings,
        values: &Values,
        offsets: Option<super::super::super::matched::Frame<'_>>,
    ) {
        self.bind_values(site, root.value(), bindings, values, offsets);
    }

    pub(in super::super::super) fn bind_values(
        &mut self,
        site: &Node,
        root: Option<Id>,
        bindings: &Bindings,
        values: &Values,
        offsets: Option<super::super::super::matched::Frame<'_>>,
    ) {
        let cache = &bindings.cache;
        // Frames share the formal order, including across probes with
        // different caller port numbers. Only the absolute IDs escape.
        let names: Box<[_]> = if let Some(frame) = offsets {
            frame.bindings(cache.after.len())
        } else {
            if values.is_empty() {
                return;
            }
            let mut names: Box<[_]> = values
                .iter()
                .filter_map(|(&dst, &src)| (dst < cache.after.len()).then_some((src, dst)))
                .collect();
            names.sort_unstable_by_key(|&(_, formal)| formal);
            names
        };
        if !names.is_empty() {
            self.dispatch.edit().links.push((
                site.clone(),
                Links {
                    root: root.unwrap_or(Links::CONSUMED),
                    callee: Arc::downgrade(cache),
                    names,
                },
            ));
        }
    }
}

impl Instance {
    fn arguments(&self, node: &Node) -> Option<Arguments> {
        self.cache.calls.get(&Site::new(node, self.delta))?.send(
            &self.cache.base,
            Some(&self.incoming),
            #[cfg(test)]
            self.path.as_deref(),
        )
    }
}

impl Driver<'_> {
    pub(in super::super::super::super) fn representation_arguments(
        &self,
        env: &Env,
        site: &Node,
        f: &Definition,
    ) -> Option<Arguments> {
        let dynamic = env
            .representations
            .as_ref()
            .and_then(|instance| instance.arguments(site));
        let args = dynamic
            .as_ref()
            .or_else(|| self.decisions.representation_calls.get(site))?;
        let plan = f.inferred.get()?.dispatch.as_ref()?;
        std::ptr::eq(args.callee.as_ptr(), Arc::as_ptr(&plan.cache)).then(|| args.clone())
    }
}

impl Arguments {
    pub(in super::super::super) fn linked(&self) -> bool {
        self.callee.strong_count() != 0
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = (Id, Flags)> + '_ {
        self.values.iter().copied()
    }
}

#[cfg(test)]
#[test]
fn a_live_target_outside_the_replayed_plans_cannot_supply_arguments() {
    let text: Arc<str> = "1".into();
    let header = Arc::new(yu_syntax::scan_header(text.clone()));
    let parsed = yu_syntax::parse_file(text, header, Arc::default());
    let site = Node::new_root(parsed.green().clone());
    let mut graph = Graph::default();
    let id = graph.literal(Bound::scalar(Base::Int));
    graph.expression_site(id, &site);
    let target = graph.prepare_dispatch(true).unwrap();
    let mut plans = Decisions::default();
    plans.representation_calls.insert(
        site.clone(),
        Arguments {
            callee: Arc::downgrade(&target),
            values: Rc::from([]),
            prior: None,
        },
    );
    assert!(!closed_calls(std::iter::empty(), &plans));
    let formals = LexicalPorts::from([("n", id)]);
    let binding = target.bind(&site, &formals, &[]).unwrap();
    plans.lambdas.insert(site, Arc::from(binding));
    assert!(closed_calls(std::iter::empty(), &plans));
}
