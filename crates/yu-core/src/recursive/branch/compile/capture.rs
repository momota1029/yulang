//! Capture.get uses the same input for every occurrence. Add its call
//! to the inference graph only. Capture.load_cell justifies replacing
//! the dummy argument and call by one load at run time.
use super::super::ListSpan;
use super::{Base, Call, Error, Expr, Frame, I, Place, Shape, System, Union, infer};
use std::collections::HashMap;

/// Intern each captured range across the entire module. Its inference
/// row joins the element bounds once, regardless of the number of
/// readers or aliases. A read imports only that row's scalar result.
#[derive(Default)]
pub(super) struct Spans {
    ids: HashMap<ListSpan, usize>,
    ordered: Vec<ListSpan>,
}

impl Spans {
    fn intern(&mut self, span: ListSpan, cells: &[Shape]) -> Result<usize, Error> {
        if let Some(&id) = self.ids.get(&span) {
            return Ok(id);
        }
        for element in span.slots(cells).ok_or(Error::Unbound(span.start))? {
            element.join(Shape::Scalar)?;
        }
        let id = self.ordered.len();
        self.ordered.push(span);
        self.ids.insert(span, id);
        Ok(id)
    }

    pub(super) fn append(self, graph: &mut System, rows: &mut Vec<infer::Function>, public: usize) {
        for span in self.ordered {
            let first = graph.fresh(Union::NEVER);
            let arg = graph.fresh(Union::atom(Base::Bool));
            let out = graph.fresh(Union::NEVER);
            let calls = (span.start..span.start + span.count)
                .map(|j| Call {
                    target: public + j,
                    arg,
                    out,
                })
                .collect();
            rows.push(infer::Function {
                fixed: None,
                range: first..graph.len(),
                result: Place::scalar(out),
                calls,
            });
        }
    }
}

impl Frame<'_> {
    fn import(&mut self, target: usize, shape: Shape) -> Place {
        let arg = self.graph.fresh(Union::atom(Base::Bool));
        let out = self.alloc(shape);
        self.constraints.push(Call {
            target,
            arg,
            out: out.first,
        });
        out
    }

    pub(super) fn capture(&mut self, slot: usize) -> Result<Place, Error> {
        self.code.push(I::Capture(slot));
        if let Some(lower) = self.fixed.get(slot) {
            return Ok(Place::scalar(self.graph.fresh(lower)));
        }
        let shape = *self.heads[self.public..]
            .get(slot)
            .ok_or(Error::Unbound(slot))?;
        if let Some(prior) = self.prior {
            // A private operand only transfers its producer's lower
            // bound and checks upper demands. See transfer_reader.
            // The caller isolates linked results before publication.
            let src = &prior[self.public + slot];
            debug_assert!(src.fixed.is_none());
            return Ok(Place {
                first: src.result.first,
                shape,
            });
        }
        Ok(self.import(self.public + slot, shape))
    }

    pub(super) fn captured_index(&mut self, mut span: ListSpan, key: Expr) -> Result<Place, Error> {
        let pos = self.scalar(key)?;
        self.graph.require(pos, Union::atom(Base::Int));
        // Frame slot zero held the parameter. The cell array has no parameter.
        span.start = if span.count == 0 {
            0
        } else {
            span.start.checked_sub(1).ok_or(Error::Unbound(0))?
        };
        let center = if let Some(&i) = self.lists.get(&(true, span)) {
            i
        } else {
            let id = self.shared.intern(span, &self.heads[self.public..])?;
            let i = self.import(self.heads.len() + id, Shape::Scalar).first;
            self.lists.insert((true, span), i);
            i
        };
        self.code.push(I::CapturedIndex(span));
        Ok(Place::scalar(center))
    }
}

#[test]
fn repeated_readers_import_one_range_summary() {
    let mut spans = Spans::default();
    let cells = [Shape::Scalar; 1024];
    let range = ListSpan {
        start: 0,
        count: cells.len(),
    };
    for _ in 0..1024 {
        assert_eq!(spans.intern(range, &cells), Ok(0));
    }
    let mut rows = Vec::new();
    spans.append(&mut System::default(), &mut rows, 2);
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].calls.len(), cells.len());
    for (i, call) in rows[0].calls.iter().enumerate() {
        assert_eq!(call.target, 2 + i);
        assert_eq!(call.out, rows[0].result.first);
    }
}
