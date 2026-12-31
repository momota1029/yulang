//! Draft core assumption for CheckedPrefix.Bundled.Sound.project and resume.
//! A closed solution contains its dispatch plan. Reconstituting the plan
//! must preserve identity of cache owners, live call targets, dead links,
//! source sites and dictionary routes. The surrounding pass checks the
//! compiler, sources and ordered prelude. Only a trusted compiler image
//! for that environment may enter here. Any missing owner forces a miss.
use super::*;
use rowan::Language;
use rustc_hash::FxHashMap;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::{cell::RefCell, sync::Weak};
use yu_syntax::YulangLanguage;

#[cfg(test)]
mod tests;

// Bindings in the payload register owners. Weak uses can reserve a
// number first, but never authorize a target outside this image.
pub(in super::super::super) fn encode(
    prelude: &[&Arc<Scheme>],
    f: impl FnOnce() -> Option<Vec<u8>>,
) -> Option<Vec<u8>> {
    let mut writer = Writer::default();
    for (i, scheme) in prelude.iter().enumerate() {
        if let Some(binding) = &scheme.dispatch {
            writer.index.entry(Arc::as_ptr(&binding.cache)).or_insert(i);
        }
    }
    writer.external = prelude.len();
    let _scope = Scope::enter(State::Writing(writer))?;
    let payload = f()?;
    let owners = writing(Writer::ordered)?;
    let mut bytes = postcard::to_stdvec(&(prelude.len(), owners.len())).ok()?;
    for entry in &owners {
        bytes = postcard::to_extend(entry, bytes).ok()?;
    }
    bytes.extend_from_slice(&payload);
    Some(bytes)
}

pub(in super::super::super) fn decode<T>(
    prelude: &[&Arc<Scheme>],
    bytes: &[u8],
    f: impl FnOnce(&[u8]) -> Option<T>,
) -> Option<T> {
    let ((external, count), mut rest) = postcard::take_from_bytes::<(usize, usize)>(bytes).ok()?;
    if external != prelude.len() || count > rest.len() {
        return None;
    }
    let mut owners = Vec::with_capacity(external.checked_add(count)?);
    owners.extend(
        prelude
            .iter()
            .map(|s| s.dispatch.as_ref().map(|b| b.cache.clone())),
    );
    owners.resize(external + count, None);
    let _scope = Scope::enter(State::Reading(Reader {
        owners,
        dead: FxHashMap::default(),
    }))?;
    for _ in 0..count {
        let ((i, cache), tail) = postcard::take_from_bytes::<(usize, Cache)>(rest).ok()?;
        if i < external {
            return None;
        }
        reading(|r| {
            r.owners
                .get_mut(i)?
                .replace(Arc::new(cache))
                .is_none()
                .then_some(())
        })?;
        rest = tail;
    }
    f(rest)
}

#[derive(Default)]
struct Writer {
    external: usize,
    index: FxHashMap<*const Cache, usize>,
    owners: Vec<Option<Arc<Cache>>>,
    dead: FxHashMap<*const Cache, usize>,
}

impl Writer {
    fn id(&mut self, key: *const Cache) -> usize {
        *self.index.entry(key).or_insert_with(|| {
            self.owners.push(None);
            self.external + self.owners.len() - 1
        })
    }

    // Each immutable cache can only refer to earlier allocations. Emit
    // callees first, irrespective of the order of the owning declarations.
    fn ordered(&mut self) -> Option<Vec<(usize, Arc<Cache>)>> {
        let mut edges = Vec::with_capacity(self.owners.len());
        for cache in &self.owners {
            let mut row = Vec::new();
            for link in cache.as_ref()?.calls.values().filter(|l| l.linked()) {
                let id = *self.index.get(&link.callee.as_ptr())?;
                if id >= self.external {
                    row.push(id - self.external);
                }
            }
            edges.push(row);
        }
        let components = crate::recursive::graph::partition(&edges, std::iter::empty());
        let mut ordered = Vec::with_capacity(self.owners.len());
        for group in components.members {
            let [i] = group[..] else { return None };
            if edges[i].contains(&i) {
                return None;
            }
            ordered.push((self.external + i, self.owners[i].take()?));
        }
        Some(ordered)
    }
}

struct Reader {
    owners: Vec<Option<Arc<Cache>>>,
    dead: FxHashMap<usize, Weak<Cache>>,
}

enum State {
    Writing(Writer),
    Reading(Reader),
}

thread_local! {
    static STATE: RefCell<Option<State>> = const { RefCell::new(None) };
}

struct Scope;

impl Scope {
    fn enter(state: State) -> Option<Self> {
        STATE.with_borrow_mut(|slot| {
            if slot.is_some() {
                return None;
            }
            *slot = Some(state);
            Some(Scope)
        })
    }
}

impl Drop for Scope {
    fn drop(&mut self) {
        STATE.set(None);
    }
}

fn writing<T>(f: impl FnOnce(&mut Writer) -> Option<T>) -> Option<T> {
    STATE.with_borrow_mut(|slot| match slot {
        Some(State::Writing(w)) => f(w),
        _ => None,
    })
}

fn reading<T>(f: impl FnOnce(&mut Reader) -> Option<T>) -> Option<T> {
    STATE.with_borrow_mut(|slot| match slot {
        Some(State::Reading(r)) => f(r),
        _ => None,
    })
}

pub(super) mod owner {
    use super::*;
    use serde::ser::Error as _;

    pub(in super::super) fn serialize<S: Serializer>(
        cache: &Arc<Cache>,
        s: S,
    ) -> Result<S::Ok, S::Error> {
        let id = writing(|w| {
            let i = w.id(Arc::as_ptr(cache));
            if i >= w.external {
                w.owners[i - w.external].get_or_insert_with(|| cache.clone());
            }
            Some(i)
        })
        .ok_or_else(|| S::Error::custom("missing dispatch writer"))?;
        id.serialize(s)
    }

    pub(in super::super) fn deserialize<'de, D: Deserializer<'de>>(
        d: D,
    ) -> Result<Arc<Cache>, D::Error> {
        let i = usize::deserialize(d)?;
        reading(|r| r.owners.get(i)?.clone())
            .ok_or_else(|| serde::de::Error::custom("missing dispatch owner"))
    }
}

pub(super) mod callee {
    use super::*;
    use serde::ser::Error as _;

    #[derive(Serialize, Deserialize)]
    enum Target {
        Live(usize),
        Dead(usize),
    }

    pub(in super::super) fn serialize<S: Serializer>(
        weak: &Weak<Cache>,
        s: S,
    ) -> Result<S::Ok, S::Error> {
        let target = writing(|w| {
            if weak.strong_count() != 0 {
                return Some(Target::Live(w.id(weak.as_ptr())));
            }
            let next = w.dead.len();
            Some(Target::Dead(*w.dead.entry(weak.as_ptr()).or_insert(next)))
        })
        .ok_or_else(|| S::Error::custom("missing dispatch writer"))?;
        target.serialize(s)
    }

    pub(in super::super) fn deserialize<'de, D: Deserializer<'de>>(
        d: D,
    ) -> Result<Weak<Cache>, D::Error> {
        let target = Target::deserialize(d)?;
        reading(|r| match target {
            Target::Live(i) => Some(Arc::downgrade(r.owners.get(i)?.as_ref()?)),
            Target::Dead(i) => Some(r.dead.entry(i).or_insert_with(expired).clone()),
        })
        .ok_or_else(|| serde::de::Error::custom("missing dispatch target"))
    }

    // Arguments compares even expired links by allocation identity. Drop
    // the sole strong reference before exposing the weak one.
    fn expired() -> Weak<Cache> {
        Arc::downgrade(&Arc::new(Cache {
            columns: Default::default(),
            after: Successors {
                offsets: vec![0],
                edges: vec![],
            },
            #[cfg(test)]
            snapshot: None,
            base: Table(vec![]),
            has_wide: false,
            requests: None,
            sites: FxHashMap::default(),
            calls: FxHashMap::default(),
        }))
    }
}

impl Serialize for Flags {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        self.0.serialize(s)
    }
}

impl<'de> Deserialize<'de> for Flags {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let bits = u8::deserialize(d)?;
        if bits > 15 {
            return Err(serde::de::Error::custom("invalid dispatch flags"));
        }
        Ok(Self(bits))
    }
}

impl Serialize for Site {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        (self.0, self.1, self.2 as u16).serialize(s)
    }
}

impl<'de> Deserialize<'de> for Site {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let (start, len, raw) = <(i64, u32, u16)>::deserialize(d)?;
        let kind = YulangLanguage::kind_from_raw(rowan::SyntaxKind(raw));
        if kind as u16 != raw {
            return Err(serde::de::Error::custom("invalid dispatch site"));
        }
        Ok(Self(start, len, kind))
    }
}
