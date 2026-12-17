//! DispatchTransport. Preserve the meaning of a quantified port when
//! opening a callee. A record field and a callback result can both supply
//! evidence without any corresponding payload being evaluated.

use super::*;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(in super::super) struct Flags {
    pub(super) wide: Bits,
    pub(super) rational: Bits,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Bits {
    pub(super) hit: bool,
    pub(super) excluded: bool,
}

impl Bits {
    fn add(self, other: Self) -> Self {
        Self {
            hit: self.hit || other.hit,
            excluded: self.excluded || other.excluded,
        }
    }

    fn select(self) -> bool {
        self.hit && !self.excluded
    }
}

impl Flags {
    pub(super) fn encode(least: Bound, cap: Bound) -> Self {
        let lower = least.scalars.downward();
        let bits = |b| {
            let atom = Bound::scalar(b);
            Bits {
                hit: lower.contains(b),
                excluded: cap.join(atom) != atom,
            }
        };
        Self {
            wide: bits(Base::Float),
            rational: bits(Base::Rat),
        }
    }

    pub(super) fn add(self, other: Self) -> Self {
        Self {
            wide: self.wide.add(other.wide),
            rational: self.rational.add(other.rational),
        }
    }

    pub(super) fn key(self) -> Option<Base> {
        if self.wide.select() {
            Some(Base::Float)
        } else if self.rational.select() {
            Some(Base::Rat)
        } else {
            None
        }
    }

    pub(super) fn has_hit(self) -> bool {
        self.wide.hit || self.rational.hit
    }
}

impl Table {
    pub(super) fn flags(&self, i: Id) -> Flags {
        let get = |m: &Marks| Bits {
            hit: m.hit[i],
            excluded: m.excluded[i],
        };
        Flags {
            wide: get(&self.wide),
            rational: get(&self.rational),
        }
    }
}

#[derive(Clone, Debug)]
pub(in super::super::super) struct Links {
    root: Id,
    callee: std::sync::Weak<Cache>,
    // (caller port, variable in the original callee body).
    names: Box<[(Id, Id)]>,
}

// Only a specialized call gets a bundle. An uninstantiated scheme
// contains relative port numbers and no caller-specific state.
#[derive(Clone)]
pub(in super::super::super::super) struct Arguments {
    callee: std::sync::Weak<Cache>,
    values: Rc<[(Id, Flags)]>,
}

impl Links {
    pub(super) fn downstream(&self) -> bool {
        self.callee.upgrade().is_some_and(|c| c.has_wide)
    }

    pub(super) fn send(&self, base: &Table, extra: Option<&Table>) -> Option<Arguments> {
        let mut values = Vec::new();
        for &(src, dst) in &self.names {
            let mut flags = base.flags(src);
            if let Some(t) = extra {
                flags = flags.add(t.flags(src));
            }
            if flags != Flags::default() {
                values.push((dst, flags));
            }
        }
        (!values.is_empty()).then(|| Arguments {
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
        let (_, links) = self
            .representation_links
            .iter()
            .find(|(_, l)| l.root == root)?;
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
        root: Id,
        links: &Links,
        values: &HashMap<Id, Id>,
    ) {
        let names: Box<[_]> = links
            .names
            .iter()
            .filter_map(|&(p, i)| Some((*values.get(&p)?, i)))
            .collect();
        if !names.is_empty() {
            self.representation_links.push((
                site.clone(),
                Links {
                    root,
                    names,
                    callee: links.callee.clone(),
                },
            ));
        }
    }

    pub(in super::super::super) fn bind_arguments(
        &mut self,
        site: &Node,
        root: Id,
        bindings: &Bindings,
        values: &HashMap<Id, Id>,
    ) {
        if values.is_empty() {
            return;
        }
        let cache = &bindings.cache;
        let names: Box<[_]> = values
            .iter()
            .filter_map(|(&dst, &src)| (dst < cache.after.len()).then_some((src, dst)))
            .collect();
        if !names.is_empty() {
            self.representation_links.push((
                site.clone(),
                Links {
                    root,
                    callee: Arc::downgrade(cache),
                    names,
                },
            ));
        }
    }
}

impl Instance {
    fn arguments(&self, node: &Node) -> Option<Arguments> {
        self.cache
            .calls
            .get(&Site::new(node, self.delta))?
            .send(&self.cache.base, Some(&self.incoming))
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
            .or_else(|| self.representation_calls.get(site))?;
        let plan = f.inferred.get()?.dispatch.as_ref()?;
        std::ptr::eq(args.callee.as_ptr(), Arc::as_ptr(&plan.cache)).then(|| args.clone())
    }
}

impl Arguments {
    pub(super) fn iter(&self) -> impl Iterator<Item = (Id, Flags)> + '_ {
        self.values.iter().copied()
    }
}
