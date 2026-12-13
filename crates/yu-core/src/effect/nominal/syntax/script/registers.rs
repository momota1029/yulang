//! Scalar locations for control joins and non-escaping mutable locals.
//! Snapshot each leaf on a read, so subsequent writes cannot affect aliases.
use super::*;

impl Driver<'_> {
    pub(super) fn slot(&mut self, e: Expr) -> usize {
        if let Expr::Read(i) = e {
            return i - 1;
        }
        self.push(e, Event::Private);
        self.cells.len() - 1
    }

    // §6.5 and Fresh.Interval.UnionFlow.ScriptJoin. The test is a stable
    // slot. Only the selected branch has populated its result cells.
    // Emit a lazy read for each leaf; do not force either tag on the other.
    pub(super) fn merge(&mut self, branch: usize, yes: Data, no: Data, site: &Node) -> Check<Data> {
        let tuple = matches!(yes, Data::Tuple(_));
        match (yes, no) {
            (Data::Never(_), x) | (x, Data::Never(_)) => Ok(x),
            (Data::Sequence(a), Data::Sequence(b)) => {
                let Step::Unless { test, .. } = self.steps[branch] else {
                    unreachable!()
                };
                Ok(self.select_list(test, a, b))
            }
            (Data::Cell(x), Data::Cell(y)) => Ok(self.pick(branch, x, y)),
            (Data::Label(x), Data::Label(y)) if x == y => Ok(Data::Label(x)),
            (Data::Tuple(a), Data::Tuple(b)) | (Data::List(a), Data::List(b)) => {
                if a.len() != b.len() {
                    return Err(mismatch(site));
                }
                let items = a
                    .iter()
                    .zip(b.iter())
                    .map(|(x, y)| self.merge(branch, x.clone(), y.clone(), site))
                    .collect::<Check<Vec<_>>>()?;
                Ok(if tuple {
                    Data::Tuple(items.into())
                } else {
                    Data::List(items.into())
                })
            }
            (x, y) => {
                let (a, left) = x.scalar(site)?;
                let (b, right) = y.scalar(site)?;
                let Step::Unless { test, .. } = self.steps[branch] else {
                    unreachable!()
                };
                let expr = Expr::Branch(
                    Box::new(Expr::Read(test + 1)),
                    Box::new(left),
                    Box::new(right),
                );
                Ok(match (a, b) {
                    (Some(a), Some(b)) if a == b => self.store(a, expr),
                    _ => self.inferred(expr),
                })
            }
        }
    }

    pub(super) fn snapshot(&mut self, v: &Data, site: &Node) -> Check<Data> {
        match v {
            Data::Label(_) => Ok(v.clone()),
            Data::Sequence(i) => Ok(self.copy_list(*i)),
            Data::Inferred(e) => Ok(self.inferred(e.clone())),
            Data::Scalar(ty, e) => Ok(self.store(*ty, e.clone())),
            Data::Tuple(xs) | Data::List(xs) => {
                let ys = xs
                    .iter()
                    .map(|x| self.snapshot(x, site))
                    .collect::<Check<Vec<_>>>()?;
                Ok(if matches!(v, Data::Tuple(_)) {
                    Data::Tuple(ys.into())
                } else {
                    Data::List(ys.into())
                })
            }
            _ => Err(unsupported(site)),
        }
    }

    pub(super) fn write(&mut self, target: &Data, value: Data, site: &Node) -> Check<()> {
        match (target, value) {
            (Data::Sequence(to), Data::Sequence(from)) => {
                self.weak.ties.push((*to, from));
                self.steps.push(Step::Set { to: *to, from });
            }
            (Data::Label(x), Data::Label(y)) if *x == y => (),
            (
                Data::Scalar(_, Expr::Read(i)) | Data::Inferred(Expr::Read(i)),
                Data::Scalar(_, x) | Data::Inferred(x),
            ) => {
                let from = self.slot(x);
                self.steps.push(Step::Set { to: i - 1, from });
            }
            (Data::List(xs), Data::List(ys)) | (Data::Tuple(xs), Data::Tuple(ys))
                if xs.len() == ys.len() =>
            {
                for (dst, v) in xs.iter().zip(ys.iter()) {
                    self.write(dst, v.clone(), site)?
                }
            }
            _ => return Err(mismatch(site)),
        }
        Ok(())
    }
}
