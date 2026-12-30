//! Immutable slices of nominal values in a recursive frame. The range
//! uses ordinary integer cells. Sub-slices keep the same array handle.
use super::*;

#[derive(Clone)]
pub(in super::super) struct Packed {
    pub owner: TreeFamily,
    pub entry: Option<Entry>,
    pub array: usize,
    pub lo: usize,
    pub hi: usize,
    pub origin: Option<Rc<effects::PacketOrigin>>,
}

impl Packed {
    pub(in super::super) fn len(&self) -> Expr {
        Expr::Binary(
            Op::Sub,
            Box::new(Expr::Read(self.hi + 1)),
            Box::new(Expr::Read(self.lo + 1)),
        )
    }

    pub(in super::super) fn front(&self, i: usize) -> Expr {
        if i == 0 {
            return Expr::Read(self.lo + 1);
        }
        Expr::Binary(
            Op::Add,
            Box::new(Expr::Read(self.lo + 1)),
            Box::new(Expr::Literal(Value::Num(i.into()))),
        )
    }

    pub(in super::super) fn back(&self, i: usize) -> Expr {
        if i == 0 {
            return Expr::Read(self.hi + 1);
        }
        Expr::Binary(
            Op::Sub,
            Box::new(Expr::Read(self.hi + 1)),
            Box::new(Expr::Literal(Value::Num(i.into()))),
        )
    }

    pub(super) fn trim(&self, d: &mut Driver<'_>, front: usize, back: usize) -> Data {
        Data::Packed(Rc::new(Self {
            lo: d.slot(self.front(front)),
            hi: d.slot(self.back(back)),
            ..self.clone()
        }))
    }
}
