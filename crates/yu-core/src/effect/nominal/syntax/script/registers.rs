//! Scalar locations for control joins and non-escaping mutable locals.
//! Snapshot each leaf on a read, so subsequent writes cannot affect aliases.
use super::*;

impl Driver<'_> {
    // A branch or a handler return may supply different keys on each
    // path. Join presence separately and initialize every frozen slot.
    fn merge_records(
        &mut self,
        branch: usize,
        a: Rc<Fields>,
        b: Rc<Fields>,
        site: &Node,
    ) -> Check<Data> {
        let mut fields = Fields::new();
        let mut keys: Vec<_> = a.keys().chain(b.keys()).collect();
        keys.sort_unstable();
        keys.dedup();
        for key in keys {
            let x = a.get(key);
            let y = b.get(key);
            let value = match (x, y) {
                (Some(x), Some(y))
                    if !matches!(x, Data::Optional(_)) && !matches!(y, Data::Optional(_)) =>
                {
                    self.merge(branch, x.clone(), y.clone(), site)?
                }
                _ => {
                    let split = |v: Option<&Data>| match v {
                        Some(Data::Optional(pair)) => (pair.0.clone(), Some(pair.1.clone())),
                        _ => (Data::literal(Value::Bit(v.is_some())), v.cloned()),
                    };
                    let (p, x) = split(x);
                    let (q, y) = split(y);
                    let (x, y) = match (x, y) {
                        (Some(x), Some(y)) => (x, y),
                        (Some(x), None) => (x.clone(), self.padding(&x, site)?),
                        (None, Some(y)) => (self.padding(&y, site)?, y),
                        _ => unreachable!(),
                    };
                    Data::optional(
                        self.merge(branch, p, q, site)?,
                        self.merge(branch, x, y, site)?,
                    )
                }
            };
            fields.insert(key.clone(), value);
        }
        Ok(Data::Record(None, Rc::new(fields)))
    }

    fn padding(&mut self, v: &Data, site: &Node) -> Check<Data> {
        Ok(match v {
            Data::Scalar(b, _) => Data::literal(Self::filler(*b)),
            Data::Sequence(_) => Data::Sequence(self.pack(Vec::new(), site)?),
            Data::Tuple(items) => Data::Tuple(
                items
                    .iter()
                    .map(|x| self.padding(x, site))
                    .collect::<Check<_>>()?,
            ),
            // Absence belongs to the outer field only. A dummy empty
            // record would make every required child optional at merge.
            Data::Record(None, items) => {
                let mut keys: Vec<_> = items.keys().collect();
                keys.sort_unstable();
                let mut fields = Fields::with_capacity(items.len());
                for key in keys {
                    fields.insert(key.clone(), self.padding(&items[key], site)?);
                }
                Data::Record(None, Rc::new(fields))
            }
            Data::Optional(pair) => Data::optional(
                Data::literal(Value::Bit(false)),
                self.padding(&pair.1, site)?,
            ),
            _ => return Err(unsupported(site)),
        })
    }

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
    pub(super) fn merge(
        &mut self,
        branch: usize,
        mut yes: Data,
        mut no: Data,
        site: &Node,
    ) -> Check<Data> {
        self.align_columns(&mut yes, &mut no);
        let tuple = matches!(yes, Data::Tuple(_));
        match (yes, no) {
            (Data::Never(_), x) | (x, Data::Never(_)) => Ok(x),
            (Data::Optional(a), Data::Optional(b)) => Ok(Data::optional(
                self.merge(branch, a.0.clone(), b.0.clone(), site)?,
                self.merge(branch, a.1.clone(), b.1.clone(), site)?,
            )),
            (Data::Record(None, a), Data::Record(None, b)) => {
                self.merge_records(branch, a, b, site)
            }
            (
                a @ (Data::Symbol(..) | Data::Variant(..)),
                b @ (Data::Symbol(..) | Data::Variant(..)),
            ) => self.join_tags(branch, a, b, site),
            (Data::Columns(a), Data::Columns(b)) => {
                if a.len() != b.len() {
                    return Err(mismatch(site));
                }
                let Step::Unless { test, .. } = self.steps[branch] else {
                    unreachable!()
                };
                let mut cols = Vec::with_capacity(a.len());
                for (&x, &y) in a.iter().zip(b.iter()) {
                    cols.push(self.select_list(test, x, y));
                }
                Ok(Data::Columns(cols.into()))
            }
            (Data::Pending(a), Data::Pending(b)) => {
                let Step::Unless { test, .. } = self.steps[branch] else {
                    unreachable!()
                };
                self.delayed_binary(a, b, Some(test), site)
            }
            (x @ Data::Sequence(_), y) | (x, y @ Data::Sequence(_)) => {
                let (Data::Sequence(a), Data::Sequence(b)) =
                    (self.list_input(x), self.list_input(y))
                else {
                    return Err(mismatch(site));
                };
                let Step::Unless { test, .. } = self.steps[branch] else {
                    unreachable!()
                };
                Ok(Data::Sequence(self.select_list(test, a, b)))
            }
            (Data::Cell(x), Data::Cell(y)) => Ok(self.pick(branch, x, y)),
            (Data::Label(x), Data::Label(y)) if x == y => Ok(Data::Label(x)),
            (Data::Abstract(x), Data::Abstract(y)) if x == y => Ok(Data::Abstract(x)),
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
                let (a, left) = self.scalar_input(x, site).scalar(site)?;
                let (b, right) = self.scalar_input(y, site).scalar(site)?;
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
            Data::Sequence(i) => Ok(Data::Sequence(self.copy_list(*i))),
            Data::Columns(xs) => Ok(Data::Columns(
                xs.iter().map(|&x| self.copy_list(x)).collect(),
            )),
            Data::Pending(i) => Ok(self.delayed_copy(*i)),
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
            (Data::Pending(to), v) | (Data::Sequence(to), v @ Data::Pending(_)) => {
                let from = match v {
                    Data::Pending(i) | Data::Sequence(i) => i,
                    _ => self.slot(v.scalar(site)?.1),
                };
                self.same_layout(*to, from, site)?;
                self.weak.ties.push((*to, from));
                self.steps.push(Step::Set { to: *to, from });
            }
            (
                Data::Scalar(_, Expr::Read(i)) | Data::Inferred(Expr::Read(i)),
                v @ Data::Pending(_),
            ) => {
                let (_, e) = self.scalar_input(v, site).scalar(site)?;
                let from = self.slot(e);
                self.steps.push(Step::Set { to: i - 1, from });
            }
            (Data::Columns(to), Data::Sequence(i)) if self.general_empty(i) => {
                let empty = self.empty_columns(to.len());
                self.write(target, empty, site)?;
            }
            (Data::Columns(to), Data::Columns(from)) if to.len() == from.len() => {
                for (&to, &from) in to.iter().zip(from.iter()) {
                    self.write(&Data::Sequence(to), Data::Sequence(from), site)?;
                }
            }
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
