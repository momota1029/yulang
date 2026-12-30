//! A single closed dispatch graph. Keep the sparse rows and all four
//! representation bits, including exclusions on ports without sites.
use super::*;
use rowan::Language;
use serde::{Deserialize, Serialize};
use yu_syntax::YulangLanguage;

#[derive(Serialize, Deserialize)]
pub(in super::super::super) struct Dispatch {
    body: u32,
    inputs: Box<[(String, Id)]>,
    offsets: Vec<usize>,
    edges: Vec<Id>,
    flags: Vec<u8>,
    has_wide: bool,
    sites: Vec<(u32, u32, u16, Id)>,
}

impl Dispatch {
    pub(in super::super::super) fn capture(b: &Bindings) -> Option<Self> {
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
        if !calls.is_empty() || Arc::strong_count(cache) != 1 {
            return None;
        }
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

    pub(in super::super::super) fn restore(self) -> Option<Box<Bindings>> {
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
        Some(Box::new(Bindings {
            body: self.body.into(),
            inputs: self.inputs,
            shared: None,
            cache: Arc::new(Cache {
                after: Successors {
                    offsets: self.offsets,
                    edges: self.edges,
                },
                base: Table(self.flags.into_iter().map(Flags).collect()),
                has_wide: self.has_wide,
                sites,
                calls: Default::default(),
                requests: None,
                #[cfg(test)]
                snapshot: None,
            }),
        }))
    }
}

#[test]
fn invalid_ports_or_row_offsets_cannot_be_installed() {
    let image = Prelude::standard()
        .unwrap()
        .compile_script("pub bump (x:int) = x+1".into())
        .unwrap();
    let binding = image.schemes()[0].1.dispatch.as_deref().unwrap();
    let save = || Dispatch::capture(binding).unwrap();
    let mut invalid = save();
    invalid.inputs[0].1 = invalid.flags.len();
    assert!(invalid.restore().is_none());
    let mut invalid = save();
    invalid.offsets[1] = usize::MAX;
    assert!(invalid.restore().is_none());
    let mut invalid = save();
    invalid.sites[0].2 = u16::MAX;
    assert!(invalid.restore().is_none());
}
