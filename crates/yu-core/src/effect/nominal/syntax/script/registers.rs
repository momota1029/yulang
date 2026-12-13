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

    pub(super) fn snapshot(&mut self, v: &Data, site: &Node) -> Check<Data> {
        match v {
            Data::Label(_) => Ok(v.clone()),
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
