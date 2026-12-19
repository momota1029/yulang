//! An unscoped multi-block manuscript has a fixed sequence of computations.
//! Between them (including both ends) the same two dictionary calls draw
//! any number of plain paragraphs. Only these text and site columns vary.
use super::*;
use crate::recursive::branch::lists::Op as ListOp;
use yumark::Paragraph;

type Strings = Rc<[Arc<str>]>;

#[derive(Default)]
pub(super) struct Columns {
    // In source order, two parallel columns per gap.
    values: Vec<Strings>,
    documents: Vec<(Node, usize)>,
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
    pub(super) fn collect(&mut self, doc: &Node, file: usize, ps: &mut Vec<Paragraph>) {
        let mut texts = Vec::new();
        let mut sites = Vec::new();
        ps.retain(|p| {
            if let Some((value, span)) = plain(p) {
                texts.push(Arc::from(value));
                sites.push(Arc::from(marker(file, "text", span)));
                false
            } else {
                self.values.push(std::mem::take(&mut texts).into());
                self.values.push(std::mem::take(&mut sites).into());
                true
            }
        });
        self.values.push(texts.into());
        self.values.push(sites.into());
        self.documents.push((doc.clone(), ps.len() + 1));
    }

    pub(super) fn install(&self, d: &mut Driver<'_>, params: &mut Parameters) {
        use lists::RowShape::{Leaf, Tuple};
        let mut columns = self.values.chunks_exact(2);
        for (doc, count) in &self.documents {
            let inputs = columns
                .by_ref()
                .take(*count)
                .map(|pair| lists::Columns {
                    shape: Tuple(Rc::new([Leaf, Leaf])),
                    slots: Rc::new([d.text_input(pair[0].clone()), d.text_input(pair[1].clone())]),
                })
                .collect();
            params.paragraphs.insert(doc.clone(), inputs);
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
        &self,
        doc: &Node,
        ps: &mut Vec<Paragraph>,
    ) -> Option<Rc<[lists::Columns]>> {
        let gaps = self.parameters()?.paragraphs.get(doc)?;
        ps.retain(|p| plain(p).is_none());
        debug_assert_eq!(gaps.len(), ps.len() + 1);
        Some(gaps.clone())
    }
}
