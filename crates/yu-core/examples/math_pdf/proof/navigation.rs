//! In-memory navigation for a single accepted Yumark composition. IDs are
//! paragraph indices in this revision, never strings compared by the reader.
use super::{mixed::Paragraph, print::Reference, scene};
use serde::Serialize;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use yu_core::typeset::pdf::Placement;

#[derive(Clone, Copy, Serialize, Debug)]
struct Site {
    page: usize,
    left: f32,
    right: f32,
    top: f32,
    bottom: f32,
}

impl Site {
    fn valid(&self, width: f32, height: f32) -> bool {
        self.left >= 0.
            && self.right <= width
            && self.right > self.left
            && self.top >= 0.
            && self.bottom <= height
            && self.bottom > self.top
    }
    fn extend(&mut self, b: Site) {
        self.left = self.left.min(b.left);
        self.right = self.right.max(b.right);
        self.top = self.top.min(b.top);
        self.bottom = self.bottom.max(b.bottom);
    }
}

#[derive(Default)]
pub(super) struct Geometry {
    rows: Vec<Vec<(usize, Site)>>,
    bounds: BTreeMap<usize, Vec<Site>>,
}

impl Geometry {
    pub fn place(&mut self, p: &Placement, text: &Paragraph) {
        if self.rows.len() <= p.paragraph {
            self.rows.resize_with(p.paragraph + 1, Vec::new);
        }
        let rows = &mut self.rows[p.paragraph];
        let at = Site {
            page: p.page,
            left: p.left,
            right: p.right,
            top: p.top,
            bottom: p.bottom,
        };
        // Keep full paragraph bounds separate from the small link target.
        // Each page of a split proof needs its own reading mask.
        let bounds = self.bounds.entry(p.paragraph).or_default();
        match bounds.last_mut() {
            Some(old) if old.page == at.page => old.extend(at),
            _ => bounds.push(at),
        }
        // For a numbered display the last full-range placement is its tag.
        if text.display_math && text.end_label.is_some() && p.bytes == (0..text.byte_len()) {
            rows.clear();
        }
        let full = text.navigation_level().is_some() || text.contents_target.is_some();
        if let Some((line, site)) = rows.last_mut() {
            if *line == p.row && site.page == p.page {
                // A long theorem or a plain anchor must not consume its entire paragraph.
                if full || site.right - site.left < 92. {
                    site.extend(at);
                }
                return;
            }
            if !full {
                return;
            }
        }
        rows.push((p.row, at));
    }
}

#[derive(Clone, Serialize)]
struct Place {
    id: usize,
    site: Site,
    title: String,
}

#[derive(Serialize)]
struct Usage {
    source: usize,
    site: Site,
    group: Option<usize>,
    section: String,
    excerpt: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    context: Option<String>,
}

#[derive(Serialize)]
struct Passage {
    bounds: Vec<Site>,
    #[serde(skip_serializing_if = "Option::is_none")]
    display_name: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    claim: Option<usize>,
    id: usize,
    site: Site,
    text: String,
    section: Option<usize>,
}

#[derive(Serialize)]
struct Node {
    family: String,
    number: String,
    id: usize,
    title: String,
    labels: Vec<String>,
    level: Option<i8>,
    sites: Vec<Site>,
    contents: Vec<Place>,
    uses: Vec<Usage>,
    before: Option<Place>,
    after: Option<Place>,
}

#[derive(Default)]
pub(super) struct Navigation {
    nodes: BTreeMap<usize, Node>,
    passages: BTreeMap<usize, Vec<Passage>>,
    targets: BTreeMap<usize, Vec<usize>>,
    rows: BTreeMap<usize, Vec<(usize, usize, Site)>>,
    style: (u32, bool),
}

fn brief(s: &str) -> String {
    s.chars()
        .filter(|c| !c.is_control() && !matches!(c, '\u{fffc}' | '\u{ad}' | '\u{200b}'))
        .take(64)
        .collect::<String>()
        .trim()
        .to_owned()
}

// Center the excerpt near the occurrence, even in a long single paragraph.
// Work on bounded prefixes and suffixes, preserving Unicode boundaries.
fn excerpt(s: &str, glyph: Option<(usize, usize)>) -> String {
    let at = glyph.map_or(0, |(_, byte)| byte);
    let start = s
        .get(..at)
        .and_then(|p| p.char_indices().rev().nth(22))
        .map_or(0, |(i, _)| i);
    let text = brief(&s[start..]);
    if start > 0 {
        format!("…{text}")
    } else {
        text
    }
}

// Repeated uses in a single paragraph must be individually searchable.
// Split only between occurrences of the *same* target, at a clause boundary.
fn clause<'a>(s: &'a str, at: usize, offsets: &BTreeSet<usize>) -> Option<(&'a str, usize)> {
    use std::ops::Bound::{Excluded, Unbounded};
    if offsets.len() < 2 || !s.is_char_boundary(at) {
        return None;
    }
    let divide = |left, right| {
        let between = s.get(left..right)?;
        let cut = between
            .rfind(['。', '！', '？', '\n'])
            .or_else(|| between.rfind(['、', ',', ';', '；', '，']))
            .map(|i| i + between[i..].chars().next().unwrap().len_utf8())
            .unwrap_or(between.len());
        Some(left + cut)
    };
    let start = match offsets.range(..at).next_back() {
        Some(&prev) => divide(prev, at)?,
        None => 0,
    };
    let end = match offsets.range((Excluded(at), Unbounded)).next() {
        Some(&next) => divide(at, next)?,
        None => s.len(),
    };
    Some((s.get(start..end)?, at - start))
}

#[test]
fn repeated_uses_keep_distinct_unicode_clauses() {
    let s = "証明　定理1から第一項、再び定理1より第二項。定理1から第三項。";
    let points: BTreeSet<_> = s.match_indices("定理").map(|(i, _)| i).collect();
    for (&p, word) in points.iter().zip(["第一項", "第二項", "第三項"]) {
        let (text, local) = clause(s, p, &points).unwrap();
        assert!(text[local..].starts_with("定理"));
        assert!(text.contains(word));
        assert_eq!(text.matches("定理").count(), 1);
    }
}

impl Navigation {
    pub fn build(
        ps: &[Paragraph],
        geometry: Geometry,
        labels: &scene::references::Index<'_>,
        links: Vec<Reference>,
        width: f32,
        height: f32,
    ) -> Self {
        let mut out = Self {
            style: labels.navigation_style,
            ..Self::default()
        };
        let mut groups = vec![None; ps.len()];
        let mut section = None;
        let mut last = BTreeMap::new();
        let mut keys: BTreeMap<usize, Vec<String>> = BTreeMap::new();
        let mut counters = BTreeMap::new();
        for (key, label) in labels.navigation_labels() {
            counters
                .entry(label.paragraph)
                .or_insert((label.family, label.text));
            keys.entry(label.paragraph)
                .or_default()
                .push(key.to_owned());
        }
        let wanted: BTreeSet<_> = links.iter().map(|l| l.target).collect();
        let mut first_dest = BTreeMap::new();
        for l in &links {
            first_dest.entry(l.target).or_insert(l.destination);
        }
        let mut citations = BTreeSet::new();
        for link in &links {
            citations.insert((link.source, link.target));
        }
        let mut previous = None;
        for (id, p) in ps.iter().enumerate() {
            let level = p.navigation_level();
            if level.is_some() {
                section = Some(id);
            }
            groups[id] = section;
            // Search includes labels with no readers yet. Keep ordinary text
            // out of the hit map, keyed by its own paragraph instead.
            if p.contents_target.is_none()
                && let Some(&(_, site)) = geometry.rows.get(id).and_then(|r| r.first())
                && site.valid(width, height)
            {
                let text = p.plain_text().trim();
                if !text.is_empty() {
                    // Only associate an adjacent statement explicitly cited
                    // in the proof. Never infer a logical dependency.
                    let claim = previous.filter(|&k| {
                        (text.starts_with("証明　") || text.starts_with("Proof "))
                            && citations.contains(&(id, k))
                            && groups[k] == section
                    });
                    let (family, number) = counters.get(&id).copied().unwrap_or_default();
                    previous = matches!(family, "proposition" | "lemma" | "theorem" | "corollary")
                        .then_some(id);
                    // Report a separately delimited short name, without
                    // splitting a source span or changing the typeset text.
                    let display_name = (family == "definition")
                        .then(|| {
                            let (name, body) =
                                text.strip_prefix(number)?.trim_start().split_once('　')?;
                            (!name.is_empty()
                                && !body.trim().is_empty()
                                && name.chars().count() <= 36
                                && !name.contains(['。', '、', '？', '！', '\n']))
                            .then(|| name.to_owned())
                        })
                        .flatten();
                    out.passages.entry(site.page).or_default().push(Passage {
                        bounds: geometry
                            .bounds
                            .get(&id)
                            .into_iter()
                            .flatten()
                            .copied()
                            .filter(|b| b.valid(width, height))
                            .collect(),
                        display_name,
                        claim,
                        id,
                        site,
                        section,
                        text: text.to_owned(),
                    });
                }
            }
            if level.is_none() && !wanted.contains(&id) && !keys.contains_key(&id) {
                continue;
            }
            let mut sites: Vec<_> = geometry
                .rows
                .get(id)
                .into_iter()
                .flatten()
                .map(|&(_, s)| s)
                .filter(|s| s.valid(width, height))
                .collect();
            if sites.is_empty()
                && let Some(&(page, point)) = first_dest.get(&id)
            {
                let s = Site {
                    page,
                    left: point.x,
                    top: point.y,
                    right: (point.x + 16.).min(width),
                    bottom: (point.y + 12.).min(height),
                };
                if s.valid(width, height) {
                    sites.push(s);
                }
            }
            let Some(&site) = sites.first() else { continue };
            let labels = keys.remove(&id).unwrap_or_default();
            let mut title = brief(p.end_label.as_deref().unwrap_or_else(|| p.plain_text()));
            if title.is_empty() {
                title = labels.first().cloned().unwrap_or_default();
            }
            let mut before = None;
            if let Some(rank) = level {
                let here = Place {
                    id,
                    site,
                    title: title.clone(),
                };
                before = last.insert(rank, here.clone());
                if let Some(prev) = &before
                    && let Some(n) = out.nodes.get_mut(&prev.id)
                {
                    n.after = Some(here);
                }
            }
            for s in &sites {
                let ids = out.targets.entry(s.page).or_default();
                if ids.last() != Some(&id) {
                    ids.push(id);
                }
            }
            let (family, number) = counters.remove(&id).unwrap_or_default();
            out.nodes.insert(
                id,
                Node {
                    family: family.to_owned(),
                    number: number.to_owned(),
                    id,
                    title,
                    labels,
                    level,
                    sites,
                    before,
                    after: None,
                    contents: vec![],
                    uses: vec![],
                },
            );
        }
        // Deduplicate fragments by the shaped link start. Distinct links on
        // one line remain separate. A generated contents paragraph is one row.
        let mut seen = BTreeSet::new();
        let mut indexed = BTreeSet::new();
        let mut offsets = BTreeMap::new();
        for l in &links {
            if let Some((_, byte)) = l.glyph {
                offsets
                    .entry((l.source, l.target))
                    .or_insert_with(BTreeSet::new)
                    .insert(byte);
            }
        }
        for l in links {
            let Some(node) = out.nodes.get_mut(&l.target) else {
                continue;
            };
            let p = &ps[l.source];
            let r = l.rect;
            let site = Site {
                page: l.page,
                left: r.left(),
                top: r.top(),
                right: r.right(),
                bottom: r.bottom(),
            };
            if !site.valid(width, height) {
                continue;
            }
            if p.contents_target == Some(l.target) {
                if !indexed.insert((l.source, l.target)) {
                    continue;
                }
                let mut first = None;
                for &(_, row) in geometry.rows.get(l.source).into_iter().flatten() {
                    if row.valid(width, height) {
                        first.get_or_insert(row);
                        out.rows
                            .entry(row.page)
                            .or_default()
                            .push((l.source, l.target, row));
                    }
                }
                let site = first.unwrap_or_else(|| {
                    out.rows
                        .entry(site.page)
                        .or_default()
                        .push((l.source, l.target, site));
                    site
                });
                node.contents.push(Place {
                    id: l.source,
                    site,
                    title: node.title.clone(),
                });
            } else {
                if let Some((start, _)) = l.glyph
                    && !seen.insert((l.source, start, l.target))
                {
                    continue;
                }
                let group = groups[p.bottom_at.map_or(l.source, |(at, _)| at)];
                let local = l.glyph.and_then(|(_, at)| {
                    clause(p.plain_text(), at, offsets.get(&(l.source, l.target))?)
                });
                node.uses.push(Usage {
                    source: l.source,
                    site,
                    group,
                    section: group.map(|i| brief(ps[i].plain_text())).unwrap_or_default(),
                    context: local.map(|(text, _)| text.trim().to_owned()),
                    excerpt: local.map_or_else(
                        || excerpt(p.plain_text(), l.glyph),
                        |(text, at)| excerpt(text, Some((0, at))),
                    ),
                });
            }
        }
        out
    }

    pub fn view(&self, first: usize, end: usize) -> Value {
        let ids: BTreeSet<_> = self
            .targets
            .range(first..end)
            .flat_map(|(_, v)| v)
            .collect();
        let targets: Vec<_> = ids.into_iter().map(|id| &self.nodes[id]).collect();
        let mut rows = Vec::new();
        let mut peers = BTreeMap::new();
        for (_, entries) in self.rows.range(first..end) {
            for &(id, target, site) in entries {
                let n = &self.nodes[&target];
                rows.push(json!({"id":id,"target":target,"site":site,"body":n.sites[0]}));
                peers.entry(target).or_insert(&n.contents);
            }
        }
        let passages: Vec<_> = self
            .passages
            .range(first..end)
            .flat_map(|(_, p)| p)
            .collect();
        json!({"version":1,"passages":passages,"targets":targets,"rows":rows,"peers":peers,
               "hover":self.style.0,"underline":self.style.1})
    }
}
