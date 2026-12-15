//! §3b.3. Read the same sequence of projections for inference and
//! execution. Length coverage is independent of the list's element type.
use super::*;

pub(in super::super) fn uses_list(block: &Node) -> bool {
    block
        .children()
        .filter(|n| n.kind() == K::CaseArm)
        .filter_map(|arm| arm.first_child())
        .any(|pat| {
            pat.first_child()
                .is_some_and(|x| x.kind() == K::ListPattern)
        })
}

pub(in super::super) struct Plan {
    front: usize,
    back: usize,
    spread: bool,
    pub parts: Vec<(Projection, Node)>,
}

pub(in super::super) enum Projection {
    Front(usize),
    Rest,
    Back(usize),
    Whole,
}

impl Plan {
    pub fn read(pat: &Node) -> Check<Self> {
        let head = single(pat)?;
        if head.kind() != K::ListPattern {
            if head.kind() != K::IdentifierPattern {
                return Err(mismatch(pat));
            }
            return Ok(Self {
                front: 0,
                back: 0,
                spread: true,
                parts: vec![(Projection::Whole, pat.clone())],
            });
        }
        let mut parts = Vec::new();
        let mut spread = None;
        for item in head.children() {
            match item.kind() {
                K::Pattern => parts.push((Projection::Front(parts.len()), item)),
                K::ListPatternSpreadItem => {
                    if spread.is_some() {
                        return Err(error(&item, Cause::Arity));
                    }
                    spread = Some(parts.len());
                    if let Some(rhs) = item.first_child()
                        && !one(&rhs, K::IdentifierPattern)
                            .and_then(|n| identifier(&n))
                            .is_ok_and(|x| x == "_")
                    {
                        parts.push((Projection::Rest, rhs));
                    }
                }
                _ => return Err(unsupported(&item)),
            }
        }
        let front = spread.unwrap_or(parts.len());
        let mut back = 0;
        for (part, _) in parts[front..].iter_mut().rev() {
            if matches!(part, Projection::Front(_)) {
                back += 1;
                *part = Projection::Back(back);
            }
        }
        Ok(Self {
            front,
            back,
            spread: spread.is_some(),
            parts,
        })
    }

    pub fn fits(&self, len: usize) -> bool {
        let width = self.front + self.back;
        len == width || (self.spread && len > width)
    }

    pub fn length(&self, d: &mut Driver<'_>, value: &Data, site: &Node) -> Check<Expr> {
        let src = match value {
            Data::List(xs) => return Ok(Expr::Literal(Value::Num(xs.len().into()))),
            Data::Packed(xs) => return Ok(xs.len()),
            Data::Sequence(i) => *i,
            Data::Columns(cols) => cols[0],
            _ => return Err(mismatch(site)),
        };
        Ok(d.list_length(src))
    }

    pub fn test(&self, size: Expr) -> Data {
        let width = Expr::Literal(Value::Num((self.front + self.back).into()));
        let compare = Expr::Binary(
            if self.spread { Op::Less } else { Op::Eq },
            Box::new(size),
            Box::new(width),
        );
        let test = if self.spread {
            Expr::Branch(
                Box::new(compare),
                Box::new(Expr::Literal(Value::Bit(false))),
                Box::new(Expr::Literal(Value::Bit(true))),
            )
        } else {
            compare
        };
        Data::Scalar(Base::Bool, test)
    }

    pub fn select(
        &self,
        d: &mut Driver<'_>,
        value: &Data,
        position: &Projection,
        size: &Expr,
        site: &Node,
    ) -> Check<Data> {
        if let Data::Packed(xs) = value {
            return match position {
                Projection::Whole => Ok(value.clone()),
                Projection::Front(i) => d.packed_item(xs, xs.front(*i), site),
                Projection::Back(i) => d.packed_item(xs, xs.back(*i), site),
                Projection::Rest => Ok(xs.trim(d, self.front, self.back)),
            };
        }
        if let Data::List(xs) = value {
            // The caller has already proved the length test. In
            // particular, no index is read in a skipped arm.
            return Ok(match position {
                Projection::Whole => value.clone(),
                Projection::Front(i) => xs[*i].clone(),
                Projection::Back(i) => xs[xs.len() - i].clone(),
                Projection::Rest => Data::List(xs.trim(self.front, self.back)),
            });
        }
        let index = match position {
            Projection::Whole => return Ok(value.clone()),
            Projection::Rest => {
                let mut trim = |source: usize| {
                    let to = d.emit_list(
                        ListOp::Trim {
                            source,
                            front: self.front,
                            back: self.back,
                        },
                        Expr::Read(source + 1),
                    );
                    d.list_links.push((source, to));
                    to
                };
                return match value {
                    Data::Sequence(i) => Ok(Data::Sequence(trim(*i))),
                    Data::Columns(cols) if cols.shape.flat() => Ok(Data::Columns(Columns {
                        shape: cols.shape.clone(),
                        slots: cols.iter().copied().map(trim).collect(),
                    })),
                    _ => Err(unsupported(site)),
                };
            }
            Projection::Front(i) => Expr::Literal(Value::Num((*i).into())),
            Projection::Back(i) => Expr::Binary(
                Op::Sub,
                Box::new(size.clone()),
                Box::new(Expr::Literal(Value::Num((*i).into()))),
            ),
        };
        match value {
            Data::Sequence(i) => Ok(d.list_index(*i, index)),
            Data::Columns(cols) => {
                let key = d.slot(index);
                Ok(cols.read(d, key, false))
            }
            _ => Err(mismatch(site)),
        }
    }
}

// The least spread width covers every larger length. Only
// unguarded, irrefutable items can cover a length on their own.
#[derive(Default)]
pub(in super::super) struct LengthSet {
    exact: std::collections::HashSet<usize>,
    open: Option<usize>,
    gap: usize,
}

impl LengthSet {
    pub fn add(&mut self, plan: &Plan) {
        let width = plan.front + plan.back;
        if plan.spread {
            self.open = Some(self.open.map_or(width, |old| old.min(width)));
        } else {
            self.exact.insert(width);
            // Every contiguous length is visited once, even if callers
            // query coverage after every arm.
            while self.exact.remove(&self.gap) {
                self.gap += 1;
            }
        }
    }

    pub fn full(&self) -> bool {
        self.open.is_some_and(|n| self.gap >= n)
    }
}
