//! CheckedPrefix.Bundled.embedded_exact. The executable owns these
//! bytes. They never come from the input file or the user's cache.
use super::*;
use graph::representations::image as dispatch;
use serde::{Deserialize, Serialize};
use sites::{Plans, Site};

mod delayed;
pub(super) use delayed::Delayed;
pub(in super::super::super) use delayed::Pass;
mod generate;
mod sites;

const IMAGE: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/standard.headers"));

// A cursor belongs to a single check. The shared steps carry the original
// schemes, while syntax and local groups are rebound in the current driver.
pub(super) struct Replay {
    external: Vec<std::sync::Weak<Scheme>>,
    steps: Vec<delayed::Stage>,
}

impl Replay {
    pub(super) fn matches(&self, current: &Owners) -> bool {
        // A delayed call can name a prelude owner absent from the first
        // publication. A matching name alone cannot validate that link.
        self.external.len() == current.len()
            && self
                .external
                .iter()
                .zip(current)
                .all(|(old, (_, s))| std::ptr::eq(old.as_ptr(), Arc::as_ptr(s)))
    }
}

#[derive(Serialize, Deserialize)]
struct Stored {
    headers: Vec<Head>,
    plans: Plans,
    live_calls: usize,
    waits: retry::SavedWaits,
}

#[derive(Serialize, Deserialize)]
struct Head {
    body: Site,
    position: Option<usize>,
    entry: Option<usize>,
    initial: bool,
    recursive: bool,
    scheme: Option<Arc<Scheme>>,
}

impl Stored {
    fn save(key: &Context, saved: Published) -> Option<Self> {
        let headers = saved
            .headers
            .into_iter()
            .map(|h| {
                Some(Head {
                    body: Site::save(key, &h.body)?,
                    position: h.position,
                    entry: h.entry,
                    initial: h.initial,
                    recursive: h.recursive,
                    scheme: h.scheme,
                })
            })
            .collect::<Option<_>>()?;
        Some(Self {
            headers,
            plans: Plans::save(key, &saved.plans)?,
            live_calls: saved.live_calls,
            waits: saved.waits,
        })
    }

    fn read(&self, d: &Driver<'_>, key: &Context, waits: retry::SavedWaits) -> Option<Published> {
        let headers = self
            .headers
            .iter()
            .map(|h| {
                Some(Header {
                    body: h.body.read(key)?,
                    position: h.position,
                    entry: h.entry,
                    initial: h.initial,
                    recursive: h.recursive,
                    scheme: h.scheme.clone(),
                })
            })
            .collect::<Option<_>>()?;
        Some(Published {
            headers,
            plans: self.plans.read(d, key)?,
            live_calls: self.live_calls,
            waits,
        })
    }
}

pub(super) fn read(
    key: &Context,
    d: &Driver<'_>,
    owners: Owners,
    later: &mut Delayed,
) -> Option<Saved> {
    if generate::recording() {
        generate::INPUT.replace(Some(owners));
        *later = Delayed::Recording { verified: 0 };
        return None;
    }
    #[cfg(test)]
    if let Some(bytes) = generate::test_image() {
        return find(&bytes, key, d, &owners);
    }
    find(IMAGE, key, d, &owners)
}

fn find(bytes: &[u8], key: &Context, d: &Driver<'_>, owners: &Owners) -> Option<Saved> {
    if bytes.is_empty() {
        return None;
    }
    let wanted = postcard::to_stdvec(key).ok()?;
    // Borrow each payload, decoding only the matching program group.
    let mut rest = bytes;
    while !rest.is_empty() {
        let ((candidate, payload), next) =
            postcard::take_from_bytes::<(&[u8], &[u8])>(rest).ok()?;
        if candidate == wanted {
            let external: Vec<_> = owners.iter().map(|(_, s)| s).collect();
            let (mut first, steps): (Stored, Vec<delayed::Stage>) =
                dispatch::decode(&external, payload, |b| postcard::from_bytes(b).ok())?;
            let waits = std::mem::take(&mut first.waits);
            return Some(Saved {
                first: first.read(d, key, waits)?,
                later: (!steps.is_empty()).then(|| {
                    Rc::new(Replay {
                        external: external.into_iter().map(Arc::downgrade).collect(),
                        steps,
                    })
                }),
            });
        }
        rest = next;
    }
    None
}

#[cfg(test)]
thread_local! {
    static INSTALLED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(super) fn restored(headers: &[Header]) {
    INSTALLED.set(headers.iter().filter(|h| h.scheme.is_some()).count());
}

#[cfg(test)]
mod tests;
