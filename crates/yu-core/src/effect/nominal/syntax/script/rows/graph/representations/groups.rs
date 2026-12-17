//! GroupedDispatch. Every occurrence in a shared unary dictionary
//! request uses one receiver type. Its raw expression remains local.
use super::*;

// Preserve the source port order before collapsing cycles. A method
// inherited through another call can contribute even if its field is
// outside this function. Only local field sites receive a dispatch key.
pub(super) fn requests(g: &Graph, sites: &[(Id, Node)]) -> Box<[(Id, Option<Site>)]> {
    if g.elements.len() < 2
        || !g
            .elements
            .iter()
            .any(|(_, k, _)| k.as_ref().is_some_and(|k| k.member.is_some()))
    {
        return Box::default();
    }
    let fields: HashMap<_, _> = sites
        .iter()
        .filter(|(_, n)| n.kind() == K::FieldTail)
        .filter_map(|(i, n)| {
            Some((
                (*i, attached::MemberSite::read(n)?.range.start),
                Site::new(n, 0),
            ))
        })
        .collect();
    g.elements
        .iter()
        .map(|(id, key, _)| {
            let site = key
                .as_ref()
                .and_then(|k| k.member.as_ref())
                .and_then(|m| fields.get(&(*id, m.range.start)))
                .copied();
            (*id, site)
        })
        .collect()
}

#[derive(Debug)]
pub(super) struct Shared {
    sites: Arc<HashMap<Site, usize>>,
    sources: Box<[Vec<Id>]>,
}

pub(super) fn bind(requests: &[(Id, Option<Site>)], groups: &[Vec<usize>]) -> Option<Arc<Shared>> {
    if requests.is_empty() || groups.is_empty() {
        return None;
    }
    let mut sites = HashMap::new();
    let mut sources = Vec::new();
    for group in groups {
        let mut local = false;
        for &i in group {
            if let Some(site) = requests[i].1 {
                sites.insert(site, sources.len());
                local = true;
            }
        }
        if local {
            sources.push(group.iter().map(|&i| requests[i].0).collect());
        }
    }
    (!sites.is_empty()).then(|| {
        Arc::new(Shared {
            sites: Arc::new(sites),
            sources: sources.into_boxed_slice(),
        })
    })
}

pub(super) struct Choices {
    sites: Arc<HashMap<Site, usize>>,
    keys: Box<[Option<Base>]>,
}

impl Choices {
    pub(super) fn get(&self, site: &Site) -> Option<Option<Base>> {
        Some(self.keys[*self.sites.get(site)?])
    }
}

impl Shared {
    pub(super) fn select(&self, base: &Table, incoming: &Table) -> Box<Choices> {
        let keys = self
            .sources
            .iter()
            .map(|ids| {
                // GroupedDispatch.test_iff. A hit at one site does not
                // discharge the upper bounds imposed by all the others.
                let accept = |s: &Marks, d: &Marks| {
                    ids.iter().any(|&i| s.hit[i] || d.hit[i])
                        && !ids.iter().any(|&i| s.excluded[i] || d.excluded[i])
                };
                if accept(&base.wide, &incoming.wide) {
                    Some(Base::Float)
                } else if accept(&base.rational, &incoming.rational) {
                    Some(Base::Rat)
                } else {
                    None
                }
            })
            .collect();
        Box::new(Choices {
            sites: self.sites.clone(),
            keys,
        })
    }
}
