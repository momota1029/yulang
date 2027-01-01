//! Resolve only direct projections. A slot or a literal may equal several
//! arguments on the recording call and identify none of them on the next.
//! The resolved expression chooses the coordinate before we check equality.
use super::*;

#[derive(Clone)]
pub(super) enum Origin {
    Unknown,
    Input(usize),
    // A local can be used more than once. Do not expand shared subtrees.
    Tuple(Rc<[Self]>),
}

impl Origin {
    pub(super) fn inputs(shape: &Shape) -> Self {
        let mut coordinates = (0..).map(Self::Input);
        Self::assemble(shape, &mut coordinates)
    }

    pub(super) fn field(&self, index: usize) -> Self {
        match self {
            Self::Tuple(fields) => fields.get(index).cloned().unwrap_or(Self::Unknown),
            _ => Self::Unknown,
        }
    }

    // Both walks follow a bounded tree without Shared nodes, never an
    // unbounded expansion of a possibly shared local origin.
    fn assemble(shape: &Shape, sources: &mut impl Iterator<Item = Self>) -> Self {
        match shape {
            Shape::Tuple(ts) => Self::Tuple(
                ts.iter()
                    .map(|field| Self::assemble(field, sources))
                    .collect(),
            ),
            _ => sources.next().unwrap_or(Self::Unknown),
        }
    }

    pub(super) fn flatten(&self, shape: &Shape, out: &mut Vec<Option<usize>>) {
        match (self, shape) {
            (Self::Tuple(parts), Shape::Tuple(ts)) if parts.len() == ts.len() => {
                for (part, field) in parts.iter().zip(ts) {
                    part.flatten(field, out);
                }
            }
            (Self::Input(i), Shape::Read(_) | Shape::Literal(_)) => out.push(Some(*i)),
            _ => out.resize(out.len() + shape.width(), None),
        }
    }

    // Substitute actual argument coordinates into a certified child.
    // The child's private cells can never refer to a caller argument.
    pub(super) fn call(args: Vec<Self>, child: &Summary) -> Self {
        let mut slots = Vec::new();
        Self::Tuple(args.into()).flatten(&child.input, &mut slots);
        let input = |i: usize| slots[i].map_or(Self::Unknown, Self::Input);
        match &child.output {
            Output::Scalar(_) => Self::Unknown,
            Output::Project(p) => {
                let actuals: Vec<_> = (0..slots.len()).map(input).collect();
                p.apply(&actuals, |fields| Self::Tuple(fields.into()))
            }
            Output::Product(p) => Self::assemble(
                &p.shape,
                &mut p.slots.iter().map(|source| match source {
                    Source::Input(i) => input(*i),
                    Source::Cell(_) => Self::Unknown,
                }),
            ),
        }
    }
}
