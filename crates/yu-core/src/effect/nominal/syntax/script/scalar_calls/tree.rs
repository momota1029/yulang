//! ProductReplay.relocated. Rebuild the complete returned value from
//! this invocation's input slots and private cells, including repetitions.
use super::*;

// An Rc product can contain the same subtree many times. Bound additional
// work before descending or allocating space for the children.
pub(super) const LIMIT: usize = 64;

pub(super) enum Tree<T> {
    Leaf(T),
    Tuple(Box<[Tree<T>]>),
}

impl<T> Tree<T> {
    pub(super) fn read(
        v: &Data,
        budget: &mut usize,
        leaf: &impl Fn(&Data) -> Option<T>,
    ) -> Option<Self> {
        *budget = budget.checked_sub(1)?;
        match v {
            Data::Tuple(xs) if xs.len() <= *budget => xs
                .iter()
                .map(|x| Self::read(x, budget, leaf))
                .collect::<Option<_>>()
                .map(Self::Tuple),
            Data::Tuple(_) => None,
            _ => leaf(v).map(Self::Leaf),
        }
    }
}

impl Tree<Output> {
    pub(super) fn output(value: &Data, first: usize, end: usize) -> Option<Self> {
        let mut remaining = LIMIT;
        Self::read(value, &mut remaining, &|v| {
            let (Data::Scalar(_, Expr::Read(slot)) | Data::Inferred(Expr::Read(slot), _)) = v
            else {
                return None;
            };
            (first < *slot && *slot <= end).then(|| Output {
                slot: *slot,
                tag: v.scalar_tag(),
            })
        })
    }

    pub(super) fn relocate(&self, slot: &impl Fn(usize) -> usize) -> Data {
        match self {
            Self::Leaf(output) => output.tag.data(Expr::Read(slot(output.slot - 1) + 1)),
            Self::Tuple(fields) => Data::Tuple(fields.iter().map(|x| x.relocate(slot)).collect()),
        }
    }
}

impl Tree<Base> {
    pub(super) fn sources(
        &self,
        v: &Data,
        read: &mut impl FnMut(&Data, Base) -> Option<()>,
    ) -> Option<()> {
        match (self, v) {
            (Self::Leaf(base), v) => read(v, *base),
            (Self::Tuple(ts), Data::Tuple(xs)) if ts.len() == xs.len() => ts
                .iter()
                .zip(xs.iter())
                .try_for_each(|(t, x)| t.sources(x, read)),
            _ => None,
        }
    }

    pub(super) fn bind(&self, v: &mut Data, bind: &mut impl FnMut(&mut Data)) {
        match (self, v) {
            (Self::Leaf(_), v) => bind(v),
            (Self::Tuple(ts), Data::Tuple(xs)) => {
                for (t, x) in ts.iter().zip(Rc::make_mut(xs)) {
                    t.bind(x, bind);
                }
            }
            _ => unreachable!("validated tuple input"),
        }
    }
}
