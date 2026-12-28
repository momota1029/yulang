//! Resolve all boxes against one immutable placement. Only after checking
//! the complete transition may the caller replace any paragraph's rows.
use super::{
    Book, Content, Error, Extent, Paragraph, Point, ReservationKind, Row, Shaper, outline::Entry,
    runs::Shaped,
};
use crate::typeset::deferred::{Answer, Evaluate, Query};
use std::{
    collections::{BTreeMap, HashMap},
    rc::Rc,
};

pub trait Labels {
    /// The printed description and the zero-based destination paragraph.
    /// The mapping must remain fixed throughout a layout.
    fn lookup_label(&self, name: &str) -> Result<(&str, usize), String>;

    /// Visit document names, printed numbers and destination paragraphs
    /// only for an explicit reference-index export. Lookup-only providers
    /// do not need to retain an enumerable table.
    fn visit_labels(&self, _visit: &mut dyn FnMut(&str, &str, usize)) {}

    /// Only the drawing selected by the line breaker contributes links.
    fn object_links(&self, _id: usize) -> Vec<super::ObjectLink> {
        Vec::new()
    }

    /// Remember the width class of a folio actually used inside a drawing.
    /// The caller may reuse the sample when another line break is needed.
    fn math_folio(&self, _paragraph: usize, _label: &str) {}
}

pub struct Deferred<'a> {
    pub evaluator: &'a dyn Evaluate,
    pub labels: &'a dyn Labels,
}

pub(super) struct Context<'a> {
    pub provider: &'a Deferred<'a>,
    pub book: &'a Book,
    pub destinations: &'a [Option<(usize, Point)>],
    pub pages: usize,
}

fn inline(s: &str) -> Result<(), String> {
    if s.contains(['\n', '\r', '\t', '\u{2028}', '\u{2029}']) {
        Err("expected a single line of deferred text".into())
    } else {
        Ok(())
    }
}

pub(super) fn measure(shaper: &mut Shaper<'_, '_>, size: f32, text: &str) -> Result<Extent, Error> {
    inline(text).map_err(Error::Deferred)?;
    if text.is_empty() {
        return Ok(Extent::default());
    }
    let (items, width) = shaper.label(text)?;
    let mut extent = Extent {
        width,
        ..Extent::default()
    };
    for glyph in &items {
        let (up, down) = shaper.ink(glyph, size);
        extent.up = extent.up.max(up);
        extent.down = extent.down.max(down);
    }
    Ok(extent)
}

impl Context<'_> {
    fn query(
        &self,
        here: usize,
        shaper: &Shaper<'_, '_>,
        size: f32,
        op: Query,
        arg: &str,
    ) -> Result<Answer, String> {
        let n = match op {
            Query::Pages => self.pages as u64,
            Query::Here => self.book.number(here),
            Query::Page => {
                let (_, target) = self.provider.labels.lookup_label(arg)?;
                let (page, _) = self
                    .destinations
                    .get(target)
                    .copied()
                    .flatten()
                    .ok_or_else(|| format!("unplaced label {arg:?}"))?;
                self.book.number(page)
            }
            Query::Reference => {
                return Ok(Answer::Text(
                    self.provider.labels.lookup_label(arg)?.0.to_owned(),
                ));
            }
            Query::Width => {
                inline(arg)?;
                let width = if arg.is_empty() {
                    0
                } else {
                    shaper
                        .label(arg)
                        .map_err(|e| format!("measuring {arg:?}: {e:?}"))?
                        .1
                };
                (width as f64 * f64::from(size) * 1000. / f64::from(shaper.face.units_per_em()))
                    .round() as u64
            }
        };
        Ok(Answer::Number(
            n.try_into().map_err(|_| "layout answer overflow")?,
        ))
    }
}

#[derive(Debug, Eq, Hash, PartialEq)]
struct Trace {
    reads: Vec<(Query, String, Answer)>,
    text: String,
    extent: Extent,
}

impl Trace {
    fn describe(&self) -> String {
        let mut parts = Vec::new();
        for (op, arg, answer) in self.reads.iter().take(8) {
            let name = match op {
                Query::Reference => "reference",
                Query::Page => "page",
                Query::Width => "width",
                Query::Here => "here",
                Query::Pages => "pages",
            };
            let arg = if matches!(op, Query::Here | Query::Pages) {
                String::new()
            } else {
                short(arg)
            };
            let value = match answer {
                Answer::Text(s) => short(s),
                Answer::Number(n) => n.to_string(),
            };
            parts.push(format!("layout::{name}({arg}) = {value}"));
        }
        if self.reads.len() > 8 {
            parts.push("…".into())
        }
        format!("[{}] -> {}", parts.join(", "), short(&self.text))
    }

    fn current(
        &self,
        mut ask: impl FnMut(Query, &str) -> Result<Answer, String>,
    ) -> Result<bool, String> {
        for (op, arg, value) in &self.reads {
            // The label table and the font of an occurrence are immutable
            // over the whole layout. Avoid even shaping the same sample.
            if !matches!(op, Query::Reference | Query::Width) && ask(*op, arg)? != *value {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

// Truncate only the diagnostic. Transition equality includes every byte.
fn short(s: &str) -> String {
    match s.char_indices().nth(64) {
        Some((cut, _)) => format!("{:?}…", &s[..cut]),
        None => format!("{s:?}"),
    }
}

// Equality checks the actual values, including strings, after hashing.
// The order and identity of occurrences are fixed for this layout.
#[derive(Eq, Hash, PartialEq)]
struct Transition {
    before: Vec<Extent>,
    results: Vec<Rc<Trace>>,
}

#[derive(Default)]
struct Occurrence {
    here: usize,
    last: Option<Rc<Trace>>,
}

#[derive(Default)]
pub(super) struct Boxes {
    positions: BTreeMap<(usize, usize), Occurrence>,
    seen: HashMap<Transition, usize>,
    changed: Option<(usize, usize, String)>,
}

impl Boxes {
    pub fn is_empty(&self) -> bool {
        self.positions.is_empty()
    }

    pub fn locate(&mut self, page: usize, row: &Row, p: &Paragraph, g: &Shaped) {
        if p.slots.is_empty() {
            return;
        }
        for &owner in &g.owners[row.glyphs.clone()] {
            if let Content::Page(k) = p.runs[owner].content
                && matches!(p.slots[k].kind, ReservationKind::Deferred(_))
            {
                self.positions.entry((row.paragraph, k)).or_default().here = page;
            }
        }
    }

    pub fn text(&self, paragraph: usize, k: usize) -> Result<&str, Error> {
        self.positions
            .get(&(paragraph, k))
            .and_then(|o| o.last.as_ref())
            .map(|t| t.text.as_str())
            .ok_or(Error::Geometry)
    }

    pub fn resolve(
        &mut self,
        ctx: &Context<'_>,
        entries: &mut [Entry],
        paragraphs: &[Paragraph],
        shaped: &[Shaped],
        shapers: &mut [Shaper<'_, '_>],
    ) -> Result<bool, Error> {
        self.changed = None;
        let mut entries = entries.iter_mut().peekable();
        for (&(i, k), occurrence) in &mut self.positions {
            let p = &paragraphs[i];
            let slot = &p.slots[k];
            let ReservationKind::Deferred(id) = slot.kind else {
                return Err(Error::Geometry);
            };
            let run = p.runs[slot.run];
            let size = run.size.unwrap_or(ctx.book.settings.size);
            let shaper = &mut shapers[run.face];
            let ask = |op, arg: &str| ctx.query(occurrence.here, shaper, size, op, arg);
            let failure = |msg: String| {
                Error::Deferred(format!(
                    "defer {id}, paragraph {} ({}): {msg}",
                    i + 1,
                    slot.description
                ))
            };
            if occurrence
                .last
                .as_ref()
                .map(|t| t.current(ask))
                .transpose()
                .map_err(failure)?
                != Some(true)
            {
                let mut reads = Vec::new();
                let text = ctx
                    .provider
                    .evaluator
                    .evaluate(id, &mut |op, arg| {
                        let value = ask(op, arg)?;
                        reads.push((op, arg.to_owned(), value.clone()));
                        Ok(value)
                    })
                    .map_err(failure)?;
                let extent = measure(shaper, size, &text).map_err(|e| failure(format!("{e:?}")))?;
                occurrence.last = Some(Rc::new(Trace {
                    reads,
                    text,
                    extent,
                }));
            }
            let trace = occurrence.last.as_ref().unwrap();
            if trace.extent != shaped[i].reserved[k] {
                while entries.next_if(|e| e.index < i).is_some() {}
                let entry = entries
                    .peek_mut()
                    .filter(|e| e.index == i)
                    .ok_or(Error::Geometry)?;
                entry.resize(&shaped[i], k, trace.extent);
                self.changed
                    .get_or_insert_with(|| (i, k, slot.description.clone()));
            }
        }
        Ok(self.changed.is_some())
    }

    pub fn check_cycle(&mut self, entries: &[Entry], shaped: &[Shaped]) -> Result<(), Error> {
        let Some((i, k, location)) = &self.changed else {
            return Ok(());
        };
        // Include automatic outline reservations. A local repetition
        // while another paragraph is still changing is not a cycle.
        let transition = Transition {
            before: entries
                .iter()
                .flat_map(|e| shaped[e.index].reserved.iter().copied())
                .collect(),
            results: self
                .positions
                .values()
                .map(|o| o.last.clone().unwrap())
                .collect(),
        };
        let round = self.seen.len() + 1;
        if let Some(first) = self.seen.get(&transition) {
            let index = self
                .positions
                .keys()
                .position(|key| key == &(*i, *k))
                .unwrap();
            let mut cycle: Vec<_> = self
                .seen
                .iter()
                .filter(|(_, n)| **n >= *first)
                .map(|(t, n)| (*n, &t.results[index]))
                .collect();
            cycle.sort_unstable_by_key(|(n, _)| *n);
            let mut steps = cycle
                .iter()
                .take(6)
                .map(|(_, t)| t.describe())
                .collect::<Vec<_>>();
            if cycle.len() > 6 {
                steps.push("…".into())
            }
            return Err(Error::Deferred(format!(
                "defer: layout oscillation (period {}, rounds {first} and {round}), paragraph {} slot {} ({location}): {}",
                round - first,
                i + 1,
                k + 1,
                steps.join(" / ")
            )));
        }
        if round >= 256 {
            return Err(Error::Deferred(format!(
                "defer: layout did not settle after {round} rounds ({location}), no repeated transition"
            )));
        }
        self.seen.insert(transition, round);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_dynamic_answers_can_invalidate_a_trace_and_a_changed_branch_stops_early() {
        let trace = Trace {
            reads: vec![
                (Query::Reference, "odd".into(), Answer::Text("補題1".into())),
                (Query::Width, "甲".into(), Answer::Number(10000)),
                (Query::Pages, String::new(), Answer::Number(2)),
                (Query::Page, "odd".into(), Answer::Number(1)),
            ],
            text: "1".into(),
            extent: Extent::default(),
        };
        let mut asked = Vec::new();
        assert!(
            trace
                .current(|op, _| {
                    asked.push(op);
                    Ok(Answer::Number(if op == Query::Pages { 2 } else { 1 }))
                })
                .unwrap()
        );
        assert_eq!(asked, [Query::Pages, Query::Page]);
        assert!(
            !trace
                .current(|op, _| {
                    assert_eq!(op, Query::Pages);
                    Ok(Answer::Number(3))
                })
                .unwrap()
        );
    }

    #[test]
    fn repetition_requires_all_reservations_and_exact_reads_and_results() {
        let mut history = std::collections::HashSet::new();
        let transition = |outline, width, page, text: &str| Transition {
            before: vec![
                Extent {
                    width: outline,
                    ..Extent::default()
                },
                Extent {
                    width,
                    ..Extent::default()
                },
            ],
            results: vec![Rc::new(Trace {
                reads: vec![(Query::Page, "odd".into(), Answer::Number(page))],
                text: text.into(),
                extent: Extent {
                    width: 500,
                    ..Extent::default()
                },
            })],
        };
        assert!(history.insert(transition(500, 1000, 1, "八")));
        assert!(history.insert(transition(1000, 1000, 1, "八")));
        assert!(history.insert(transition(1000, 1200, 1, "八")));
        assert!(history.insert(transition(1000, 1200, 2, "八")));
        assert!(history.insert(transition(1000, 1200, 2, "九")));
        assert!(!history.insert(transition(1000, 1200, 2, "八")));
    }
}
