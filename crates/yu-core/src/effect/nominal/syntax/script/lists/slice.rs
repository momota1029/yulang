//! §3.2 and ListSlice.read. Normalize the interval once in logical row
//! coordinates. Ragged columns translate that window through their lengths.
use super::*;
use crate::recursive::branch::lists::RowWindow;

impl Driver<'_> {
    pub(super) fn sequence_length(&mut self, value: &Data, site: &Node) -> Check<Expr> {
        let src = match value {
            Data::List(xs) => return Ok(Expr::Literal(Value::Num(xs.len().into()))),
            Data::Packed(xs) => return Ok(xs.len()),
            Data::Segments(xs) => return Ok(segments_length(xs)),
            Data::Sequence(i) => *i,
            Data::Columns(cols) => cols[0],
            _ => return Err(mismatch(site)),
        };
        Ok(self.list_length(src))
    }

    // Lists count rows and strings count graphemes. Clamp the same
    // half-open interval in either unit before narrowing the offsets.
    pub(in super::super) fn clipped_bounds(
        &mut self,
        len: &Expr,
        range: &flow::Range,
    ) -> (usize, usize) {
        let mut clip = |x, lower: Expr| {
            let x = Expr::Read(self.slot(x) + 1);
            let less = |a: &Expr, b: &Expr| {
                Expr::Binary(Op::Less, Box::new(a.clone()), Box::new(b.clone()))
            };
            self.slot(Expr::Branch(
                Box::new(less(&x, &lower)),
                Box::new(lower),
                Box::new(Expr::Branch(
                    Box::new(less(len, &x)),
                    Box::new(len.clone()),
                    Box::new(x),
                )),
            ))
        };
        let start = clip(range.start.clone(), Expr::Literal(Value::Num(0.into())));
        let lo = Expr::Read(start + 1);
        // The script representation already stores the last included position.
        let stop = match (&range.end, &range.bounded) {
            (None, _) => len.clone(),
            (Some(last), None) => flow::increment(last.clone()),
            (Some(last), Some(bounded)) => Expr::Branch(
                Box::new(bounded.clone()),
                Box::new(flow::increment(last.clone())),
                Box::new(len.clone()),
            ),
        };
        let end = clip(stop, lo);
        (start, end)
    }

    pub(super) fn slice_list(
        &mut self,
        value: Data,
        range: &flow::Range,
        site: &Node,
    ) -> Check<Data> {
        if let Data::Choice(slot) = value
            && self.effects.closure_bodies(slot).is_some_and(|mut arms| {
                arms.next().is_some_and(Data::is_sequence) && arms.all(Data::is_sequence)
            })
        {
            return self.dispatch(slot, site, |d, item| d.slice_list(item, range, site));
        }
        let len = self.sequence_length(&value, site)?;
        let len = Expr::Read(self.slot(len) + 1);
        let (start, end) = self.clipped_bounds(&len, range);
        let lo = Expr::Read(start + 1);
        let hi = Expr::Read(end + 1);
        let window = RowWindow::Slice(start, end);
        Ok(match value {
            Data::Sequence(src) => {
                Data::Sequence(columns::project(self, &Default::default(), window, src))
            }
            Data::Columns(cols) => cols.window(self, window),
            Data::Segments(parts) => self.segment_window(&parts, lo, hi),
            Data::List(_) => {
                let part = Segment {
                    source: Run::List(value),
                    top: None,
                    start: None,
                    end: self.slot(len),
                };
                self.segment_window(&[part], lo, hi)
            }
            Data::Packed(xs) => {
                let offset = |i| Expr::Binary(Op::Add, Box::new(xs.front(0)), Box::new(i));
                Data::Packed(Rc::new(Packed {
                    lo: self.slot(offset(lo)),
                    hi: self.slot(offset(hi)),
                    ..(*xs).clone()
                }))
            }
            _ => return Err(mismatch(site)),
        })
    }
}
