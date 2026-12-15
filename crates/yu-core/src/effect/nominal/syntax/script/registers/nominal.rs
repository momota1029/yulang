//! §6.3, §6.5, ScriptReceiverJoin. Only values of the same constructor
//! share a layout. Preserve it when the selected payload is a receiver
//! or a key of a later dictionary lookup.
use super::*;

impl Driver<'_> {
    pub(super) fn merge_nominal(
        &mut self,
        branch: usize,
        owner: &str,
        left: &Rc<Fields>,
        right: &Rc<Fields>,
        site: &Node,
    ) -> Check<Rc<Fields>> {
        if Rc::ptr_eq(left, right) {
            return Ok(left.clone());
        }
        // Immutable subtrees may be shared by several parameters.
        // Process each pair once per test, in declaration order.
        let mut done = HashMap::new();
        let mut stack = Vec::new();
        let mut frame = Frame::new(self, owner, left, right, site)?;
        loop {
            let Some((name, _)) = frame.shape.ordered.get(frame.out.len()) else {
                let fields = Rc::new(frame.out);
                let Some(parent) = stack.pop() else {
                    return Ok(fields);
                };
                done.insert((Rc::as_ptr(frame.a), Rc::as_ptr(frame.b)), fields);
                frame = parent;
                continue;
            };
            let x = frame.a.get(name).ok_or_else(|| mismatch(site))?;
            let y = frame.b.get(name).ok_or_else(|| mismatch(site))?;
            let value = match (x, y) {
                (Data::Record(Some(a), l), Data::Record(Some(b), r)) if a == b => {
                    let fields = if Rc::ptr_eq(l, r) {
                        l.clone()
                    } else if let Some(fields) = done.get(&(Rc::as_ptr(l), Rc::as_ptr(r))) {
                        fields.clone()
                    } else {
                        let next = Frame::new(self, a, l, r, site)?;
                        stack.push(frame);
                        frame = next;
                        continue;
                    };
                    Data::Record(Some(a.clone()), fields)
                }
                // Repeated occurrences were aligned at construction.
                // Widen inside the selected branch. An unselected
                // register can still be unwritten at the join.
                (Data::Scalar(a, l), Data::Scalar(b, _)) if a != b && a.below(*b) => {
                    self.merge(branch, widen(l, *b), y.clone(), site)?
                }
                (Data::Scalar(a, _), Data::Scalar(b, r)) if a != b && b.below(*a) => {
                    self.merge(branch, x.clone(), widen(r, *a), site)?
                }
                _ => self.merge(branch, x.clone(), y.clone(), site)?,
            };
            frame.out.insert(name.clone(), value);
        }
    }
}

fn widen(expr: &Expr, target: Base) -> Data {
    Data::Scalar(
        target,
        Expr::Ascribe(Union::atom(target), Box::new(expr.clone())),
    )
}

struct Frame<'a> {
    shape: Rc<attached::Shape>,
    a: &'a Rc<Fields>,
    b: &'a Rc<Fields>,
    out: Fields,
}

impl<'a> Frame<'a> {
    fn new(
        d: &Driver<'_>,
        owner: &str,
        a: &'a Rc<Fields>,
        b: &'a Rc<Fields>,
        site: &Node,
    ) -> Check<Self> {
        let shape = d.shapes.get(owner).ok_or_else(|| mismatch(site))?.clone();
        Ok(Self {
            shape,
            a,
            b,
            out: Fields::with_capacity(a.len()),
        })
    }
}
