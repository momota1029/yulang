//! §6.2. Equality observes logical elements. Only the standard list and
//! option dictionaries admit the compacted comparison of
//! CollectionEquality.packed_iff. A nominal product keeps its own Eq.
use super::super::super::operators::Infix;
use super::*;

impl Data {
    pub(in super::super) fn is_sequence(&self) -> bool {
        matches!(
            self,
            Self::List(_)
                | Self::Segments(_)
                | Self::Packed(_)
                | Self::Sequence(_)
                | Self::Columns(_)
        )
    }
}

impl Driver<'_> {
    pub(in super::super) fn equal_element(&mut self, x: Data, y: Data, site: &Node) -> Check<Data> {
        // A nested member belongs to the element, never to the enclosing
        // list/option operator site.
        let outer = self.cps.as_mut().and_then(|c| {
            c.comparison.payloads(&x, &y);
            c.comparison.target.take()
        });
        let owner = match &x {
            Data::Record(Some(name), _) if self.cps.is_some() => Some(name.clone()),
            _ => None,
        };
        let value = self.binary(x, Infix::Eq, y, site, None);
        if let Some(c) = &mut self.cps {
            let target = std::mem::replace(&mut c.comparison.target, outer);
            if let (Some(name), Some(body)) = (owner, target) {
                c.equal_element(name, body);
            }
        }
        value
    }

    fn equal_column(&mut self, x: usize, y: usize) -> Data {
        self.list_links.push((x, y));
        let value = self.element(
            ListOp::Equal {
                left: x,
                right: y,
                columns: true,
                domain: None,
            },
            Expr::Literal(Value::Bit(false)),
        );
        Data::Scalar(Base::Bool, value)
    }

    fn equal_values(&mut self, x: usize, y: usize) -> Data {
        if let Some(c) = &mut self.cps {
            c.comparison.columns(x, y);
        }
        self.equal_column(x, y)
    }

    pub(in super::super) fn equal_items(&mut self, x: Expr, y: Expr) -> Data {
        let left = self.slot(x);
        let right = self.slot(y);
        let value = self.element(
            ListOp::Equal {
                left,
                right,
                columns: false,
                domain: None,
            },
            Expr::Literal(Value::Bit(false)),
        );
        Data::Scalar(Base::Bool, value)
    }

    pub(in super::super) fn equal_lists(&mut self, l: Data, r: Data, site: &Node) -> Check<Data> {
        let (mut l, mut r) = (self.list_input(l), self.list_input(r));
        self.align_columns(&mut l, &mut r);
        match (&l, &r) {
            (Data::Sequence(a), Data::Sequence(b)) => return Ok(self.equal_values(*a, *b)),
            (Data::Sequence(i), other) | (other, Data::Sequence(i)) if self.known_empty(*i) => {
                let len = self.equality_size(other, site)?;
                return Ok(self.compare_empty(len));
            }
            (Data::Columns(a), Data::Columns(b)) => {
                // Every length column must agree before descending to
                // its packed children. The same argument covers the
                // zero/one lengths used for missing/present values.
                let (mut left, mut right) = (&a.shape, &b.shape);
                let mut depth = 0;
                let mut guards = Vec::new();
                while let (RowShape::Opt(x), RowShape::Opt(y))
                | (RowShape::List(x), RowShape::List(y)) = (left, right)
                {
                    let test = self.equal_column(a[depth], b[depth]);
                    guards.push(self.unless(test, site)?);
                    left = x;
                    right = y;
                    depth += 1;
                }
                let mut value = if *left == RowShape::Leaf && *right == RowShape::Leaf {
                    self.equal_values(a[depth], b[depth])
                } else if left != right {
                    // A computed empty payload (e.g. [nil]+[nil]) has
                    // no child layout. Compare counts without treating
                    // the original binding as a polymorphic empty.
                    let other = if *left == RowShape::Leaf && self.known_empty(a[depth]) {
                        b[depth]
                    } else if *right == RowShape::Leaf && self.known_empty(b[depth]) {
                        a[depth]
                    } else {
                        return Err(mismatch(site));
                    };
                    let len = self.list_length(other);
                    self.compare_empty(len)
                } else {
                    let child = |c: &Columns| {
                        Data::Columns(Columns {
                            shape: left.clone(),
                            slots: c.slots[depth..].into(),
                        })
                    };
                    self.equal_rows(&child(a), &child(b), site)?
                };
                for branch in guards.into_iter().rev() {
                    self.patch(branch);
                    value = self.merge(branch, value, Data::literal(Value::Bit(false)), site)?;
                }
                return Ok(value);
            }
            (Data::List(a), Data::List(b)) if a.len() != b.len() => {
                return Ok(Data::literal(Value::Bit(false)));
            }
            _ => (),
        }
        self.equal_rows(&l, &r, site)
    }

    fn compare_empty(&mut self, length: Expr) -> Data {
        let zero = Expr::Literal(Value::Num(0.into()));
        self.store(
            Base::Bool,
            Expr::Binary(Op::Eq, Box::new(length), Box::new(zero)),
        )
    }

    fn equality_size(&mut self, xs: &Data, site: &Node) -> Check<Expr> {
        Ok(match xs {
            Data::Sequence(i) => self.list_length(*i),
            Data::Columns(xs) => self.list_length(xs[0]),
            Data::List(xs) => Expr::Literal(Value::Num(xs.len().into())),
            Data::Packed(xs) => xs.len(),
            _ => return Err(mismatch(site)),
        })
    }

    fn equality_item(
        &mut self,
        xs: &Data,
        index: Expr,
        offset: Option<usize>,
        site: &Node,
    ) -> Check<Data> {
        match xs {
            Data::List(xs) => Ok(xs[offset.ok_or_else(|| mismatch(site))?].clone()),
            Data::Packed(xs) => {
                let key = Expr::Binary(Op::Add, Box::new(xs.front(0)), Box::new(index));
                self.packed_item(xs, key, site)
            }
            Data::Columns(xs) => {
                let key = self.slot(index);
                xs.read(self, key, true, site)
            }
            Data::Sequence(i) => Ok(self.list_step(*i, index)),
            _ => Err(mismatch(site)),
        }
    }

    // All arguments have been evaluated once. The length guard precedes
    // every read. Stop the first time the selected member returns false.
    fn equal_rows(&mut self, a: &Data, b: &Data, site: &Node) -> Check<Data> {
        let n = self.equality_size(a, site)?;
        let m = self.equality_size(b, site)?;
        let result = self.store(
            Base::Bool,
            Expr::Binary(Op::Eq, Box::new(n.clone()), Box::new(m)),
        );
        let mut exits = vec![self.unless(result.clone(), site)?];
        if let (Data::List(items), _) | (_, Data::List(items)) = (a, b) {
            // A literal of non-columnar values retains the different
            // constructor layouts in its individual positions.
            for i in 0..items.len() {
                let key = Expr::Literal(Value::Num(i.into()));
                let x = self.equality_item(a, key.clone(), Some(i), site)?;
                let y = self.equality_item(b, key, Some(i), site)?;
                let equal = self.equal_element(x, y, site)?;
                self.write(&result, equal, site)?;
                exits.push(self.unless(result.clone(), site)?);
            }
        } else {
            let index = self.push(Expr::Literal(Value::Num(0.into())), Event::Private);
            let head = self.steps.len();
            let more = Expr::Binary(Op::Less, Box::new(index.clone()), Box::new(n));
            exits.push(self.unless(Data::Scalar(Base::Bool, more), site)?);
            let x = self.equality_item(a, index.clone(), None, site)?;
            let y = self.equality_item(b, index.clone(), None, site)?;
            let equal = self.equal_element(x, y, site)?;
            self.write(&result, equal, site)?;
            exits.push(self.unless(result.clone(), site)?);
            let next = self.store(Base::Int, flow::increment(index.clone()));
            self.write(&Data::Scalar(Base::Int, index), next, site)?;
            self.steps.push(Step::Jump(head));
        }
        for jump in exits {
            self.patch(jump);
        }
        Ok(result)
    }
}
