//! A dispatch graph with verified direct callees. Keep the sparse rows and all four
//! representation bits, including exclusions on ports without sites.
use super::*;
use rowan::Language;
use serde::{Deserialize, Serialize};
use yu_syntax::YulangLanguage;

// Each head offset belongs to this exact source revision. Resolve the
// head via the lexical graph, never by spelling or pointer equality alone.
pub(in super::super::super) type Targets<'a> = rustc_hash::FxHashMap<u32, &'a Scheme>;

fn callee<'a>(targets: &Targets<'a>, position: u32) -> Option<&'a Arc<Cache>> {
    Some(&targets.get(&position)?.dispatch.as_ref()?.cache)
}

#[derive(Serialize, Deserialize)]
struct Call {
    start: u32,
    len: u32,
    kind: u16,
    root: Id,
    names: Box<[(Id, Id)]>,
}

#[derive(Serialize, Deserialize)]
pub(in super::super::super) struct Dispatch {
    body: u32,
    inputs: Box<[(String, Id)]>,
    offsets: Vec<usize>,
    edges: Vec<Id>,
    flags: Vec<u8>,
    has_wide: bool,
    sites: Vec<(u32, u32, u16, Id)>,
    calls: Vec<Call>,
}

impl Dispatch {
    pub(in super::super::super) fn capture(b: &Bindings, targets: &Targets<'_>) -> Option<Self> {
        let Bindings {
            cache,
            body,
            inputs,
            shared: None,
        } = b
        else {
            return None;
        };
        let Cache {
            columns: _,
            after,
            base,
            has_wide,
            sites,
            calls,
            requests: None,
            #[cfg(test)]
                snapshot: _,
        } = cache.as_ref()
        else {
            return None;
        };
        if Arc::strong_count(cache) != 1 {
            return None;
        }
        let mut routes = Vec::with_capacity(calls.len());
        for (&Site(start, len, kind), link) in calls {
            let start = u32::try_from(start).ok()?;
            let target = callee(targets, start)?;
            if link.callee.as_ptr() != Arc::as_ptr(target) {
                return None;
            }
            routes.push(Call {
                start,
                len,
                kind: kind as u16,
                root: link.root,
                names: link.names.clone(),
            });
        }
        routes.sort_unstable_by_key(|c| (c.start, c.len, c.kind));
        let mut entries = Vec::with_capacity(sites.len());
        for (&Site(start, len, kind), &i) in sites {
            entries.push((u32::try_from(start).ok()?, len, kind as u16, i));
        }
        entries.sort_unstable();
        Some(Self {
            body: u32::try_from(*body).ok()?,
            inputs: inputs.clone(),
            offsets: after.offsets.clone(),
            edges: after.edges.clone(),
            flags: base.0.iter().map(|f| f.0).collect(),
            has_wide: *has_wide,
            sites: entries,
            calls: routes,
        })
    }

    pub(in super::super::super) fn has_port(&self, id: Id) -> bool {
        id < self.flags.len()
    }

    // The location of an infix demand is the start of its right operand.
    // Capture stores the occurrences in source order.
    pub(in super::super::super) fn operation_site(&self, position: u32) -> bool {
        position >= self.body && self.sites.binary_search_by_key(&position, |e| e.0).is_ok()
    }

    pub(in super::super::super) fn restore(self, targets: &Targets<'_>) -> Option<Box<Bindings>> {
        let n = self.flags.len();
        if self.offsets.len() != n + 1
            || self.offsets.first() != Some(&0)
            || self.offsets.last() != Some(&self.edges.len())
            || !self.offsets.is_sorted()
            || self.edges.iter().any(|&i| i >= n)
            || self.inputs.iter().any(|(_, i)| *i >= n)
            || self.flags.iter().any(|&f| f > 15)
        {
            return None;
        }
        let mut sites = rustc_hash::FxHashMap::default();
        for (start, len, raw, i) in self.sites {
            let kind = YulangLanguage::kind_from_raw(rowan::SyntaxKind(raw));
            start.checked_add(len)?;
            let site = Site(start.into(), len, kind);
            if kind as u16 != raw || i >= n || sites.insert(site, i).is_some() {
                return None;
            }
        }
        let mut calls = rustc_hash::FxHashMap::default();
        for c in self.calls {
            let target = callee(targets, c.start)?;
            let kind = YulangLanguage::kind_from_raw(rowan::SyntaxKind(c.kind));
            c.start.checked_add(c.len)?;
            if kind as u16 != c.kind
                || (c.root != Links::CONSUMED && c.root >= n)
                || c.names
                    .iter()
                    .any(|&(from, to)| from >= n || to >= target.after.len())
            {
                return None;
            }
            let site = Site(c.start.into(), c.len, kind);
            let link = Links {
                root: c.root,
                callee: Arc::downgrade(target),
                names: c.names,
            };
            if calls.insert(site, link).is_some() {
                return None;
            }
        }
        Some(Box::new(Bindings {
            body: self.body.into(),
            inputs: self.inputs,
            shared: None,
            cache: Arc::new(Cache {
                columns: Default::default(),
                after: Successors {
                    offsets: self.offsets,
                    edges: self.edges,
                },
                base: Table(self.flags.into_iter().map(Flags).collect()),
                has_wide: self.has_wide,
                sites,
                calls,
                requests: None,
                #[cfg(test)]
                snapshot: None,
            }),
        }))
    }
}

// A specialized call can have a static bundle even when the enclosing
// function has no open representation ports.
#[derive(Serialize, Deserialize)]
pub(in super::super::super) struct Sent(Vec<(Id, u8)>);

impl Sent {
    pub(in super::super::super) fn capture(
        args: &Arguments,
        site: &Node,
        targets: &Targets<'_>,
    ) -> Option<Self> {
        let target = callee(targets, site.text_range().start().into())?;
        (args.callee.as_ptr() == Arc::as_ptr(target))
            .then(|| Self(args.iter().map(|(i, flags)| (i, flags.0)).collect()))
    }

    pub(in super::super::super) fn restore(
        self,
        site: &Node,
        targets: &Targets<'_>,
    ) -> Option<Arguments> {
        let target = callee(targets, site.text_range().start().into())?;
        if self
            .0
            .iter()
            .any(|&(i, flags)| i >= target.after.len() || flags > 15)
        {
            return None;
        }
        Some(Arguments {
            callee: Arc::downgrade(target),
            values: self
                .0
                .into_iter()
                .map(|(i, flags)| (i, Flags(flags)))
                .collect(),
            #[cfg(test)]
            prior: None,
        })
    }
}

#[test]
fn invalid_ports_or_row_offsets_cannot_be_installed() {
    let image = Prelude::standard()
        .unwrap()
        .compile_script("pub bump (x:int) = x+1".into())
        .unwrap();
    let binding = image.schemes()[0].1.dispatch.as_deref().unwrap();
    let save = || Dispatch::capture(binding, &Targets::default()).unwrap();
    let mut invalid = save();
    invalid.inputs[0].1 = invalid.flags.len();
    assert!(invalid.restore(&Targets::default()).is_none());
    let mut invalid = save();
    invalid.offsets[1] = usize::MAX;
    assert!(invalid.restore(&Targets::default()).is_none());
    let mut invalid = save();
    invalid.sites[0].2 = u16::MAX;
    assert!(invalid.restore(&Targets::default()).is_none());
}
