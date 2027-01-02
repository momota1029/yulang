//! An unscoped multi-block manuscript has a fixed sequence of computations.
//! Between them the renderer draws a variable number of blocks from
//! text and site columns. Linked paper images can also supply a row kind.
use super::*;
use crate::recursive::branch::lists::Op as ListOp;
use yumark::Paragraph;

type Strings = Rc<[Arc<str>]>;

#[derive(Default)]
pub(super) struct Columns {
    values: Vec<Strings>,
    documents: Vec<Document>,
    pub(super) paper: bool,
}

struct Document {
    node: Node,
    gaps: usize,
    fixed: Rc<[bool]>,
    heading: Option<rows::Heading>,
}

#[derive(Clone)]
pub(in super::super) struct Segments {
    fixed: Rc<[bool]>,
    pub gaps: Rc<[lists::Columns]>,
    pub heading: Option<rows::Heading>,
    pub paper: bool,
}

// Reuse the quotation planner's boundaries. A paragraph containing an
// expression, even one returning a string, still has its own computation.
fn plain(p: &Paragraph) -> Option<(&str, std::ops::Range<usize>)> {
    let Paragraph::Inline(leaves) = p else {
        return None;
    };
    let [Leaf::Text { value, span }] = leaves.as_slice() else {
        return None;
    };
    Some((value, span.clone()))
}

impl Columns {
    #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
    pub(super) fn len(&self) -> usize {
        self.values.len()
    }

    pub(super) fn collect(&mut self, doc: &Node, file: usize, ps: &mut Vec<Paragraph>) -> bool {
        let mut texts = Vec::new();
        let mut sites = Vec::new();
        let mut kinds = Vec::new();
        let mut keys = Vec::new();
        let blank: Arc<str> = Arc::default();
        let mut heading = None;
        let paper = self.paper;
        let mut fixed = Vec::with_capacity(ps.len());
        let mut finish =
            |texts: &mut Vec<_>, sites: &mut Vec<_>, kinds: &mut Vec<_>, keys: &mut Vec<_>| {
                self.values.push(std::mem::take(texts).into());
                self.values.push(std::mem::take(sites).into());
                if paper {
                    self.values.push(std::mem::take(kinds).into());
                    self.values.push(std::mem::take(keys).into());
                }
            };
        ps.retain(|p| {
            if let Some((value, span)) = plain(p) {
                texts.push(Arc::from(value));
                sites.push(Arc::from(marker(file, "text", span)));
                fixed.push(false);
                if paper {
                    kinds.push(blank.clone());
                    keys.push(blank.clone());
                }
                false
            } else if paper && let Some(row) = rows::block(p, file, &mut heading) {
                fixed.push(false);
                texts.push(row.value);
                sites.push(row.site);
                kinds.push(row.kind);
                keys.push(row.key);
                false
            } else {
                fixed.push(true);
                finish(&mut texts, &mut sites, &mut kinds, &mut keys);
                true
            }
        });
        finish(&mut texts, &mut sites, &mut kinds, &mut keys);
        let has_heading = heading.is_some();
        self.documents.push(Document {
            node: doc.clone(),
            gaps: ps.len() + 1,
            fixed: fixed.into(),
            heading,
        });
        has_heading
    }

    fn slots<'a>(&'a self, d: &'a mut Driver<'_>) -> impl Iterator<Item = lists::Columns> + 'a {
        use lists::RowShape::{Leaf, Tuple};
        let width = if self.paper { 4 } else { 2 };
        let shape = Tuple(vec![Leaf; width].into());
        self.values
            .chunks_exact(width)
            .map(move |row| lists::Columns {
                shape: shape.clone(),
                slots: row
                    .iter()
                    .map(|texts| d.text_input(texts.clone()))
                    .collect(),
            })
    }

    pub(super) fn install(&self, d: &mut Driver<'_>, params: &mut Parameters) {
        let mut columns = self.slots(d);
        for doc in &self.documents {
            let gaps = columns.by_ref().take(doc.gaps).collect();
            params.paragraphs.insert(
                doc.node.clone(),
                Segments {
                    gaps,
                    fixed: doc.fixed.clone(),
                    heading: doc.heading.clone(),
                    paper: self.paper,
                },
            );
        }
    }
}

impl Compiled {
    pub(super) fn rebind(&mut self, inputs: &Inputs) -> bool {
        // Check both windows before committing either. An unsuccessful
        // attempt leaves the previous complete image available for undo.
        let Some(steps) = self
            .script
            .steps
            .get_mut()
            .get_mut(self.prose_pc..)
            .and_then(|s| s.get_mut(..inputs.prose.values.len()))
        else {
            return false;
        };
        if self.script.words.is_some()
            || !steps
                .iter()
                .all(|step| matches!(step, Step::List(op) if matches!(op.op, ListOp::Texts(_))))
            || !self.script.code.rebind_text(self.first, &inputs.values)
        {
            return false;
        }
        #[cfg(all(feature = "pdf", not(target_arch = "wasm32")))]
        for call in &mut self.script.panel_calls {
            call.rebind(self.first, &inputs.values);
        }
        for (step, value) in steps.iter_mut().zip(&inputs.prose.values) {
            let Step::List(op) = step else { unreachable!() };
            op.op = ListOp::Texts(value.clone());
        }
        true
    }
}

impl Driver<'_> {
    pub(in super::super) fn paragraph_inputs(
        &mut self,
        doc: &Node,
        owner: Option<&str>,
        ps: &mut Vec<Paragraph>,
    ) -> Check<Option<Segments>> {
        if let Some(params) = self.parameters() {
            let Some(rows) = params.paragraphs.get(doc) else {
                return Ok(None);
            };
            // Reuse the planner's decisions. On a mismatch discard
            // the whole window rather than archive stale literals.
            if rows.fixed.len() != ps.len() {
                return Err(unsupported(doc));
            }
            let mut mask = rows.fixed.iter();
            ps.retain(|_| *mask.next().unwrap());
            debug_assert_eq!(rows.gaps.len(), ps.len() + 1);
            return Ok(Some(rows.clone()));
        }
        Ok(self.one_shot_segments(doc, owner, ps))
    }

    fn one_shot_segments(
        &mut self,
        doc: &Node,
        owner: Option<&str>,
        ps: &mut Vec<Paragraph>,
    ) -> Option<Segments> {
        // A one-shot print needs no revision key or input rebinding.
        // Use the existing plan, and only pay for a dispatch per fixed
        // block when plain paragraphs outnumber the fixed blocks.
        if doc.kind() != K::Manuscript || ps.len() < 2 || !self.bundled_paper(owner) {
            return None;
        }
        let needed = ps.len() / 2 + 1;
        ps.iter().filter_map(plain).nth(needed - 1)?;
        let file = self.link?.source_id(doc);
        let mut columns = Columns::default();
        columns.collect(doc, file, ps);
        Some(Segments {
            gaps: columns.slots(self).collect(),
            fixed: Rc::default(),
            heading: None,
            paper: false,
        })
    }
}
