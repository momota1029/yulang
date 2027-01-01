//! §4b.2–3. A vector owns one immutable column, a matrix additionally
//! carries the checked row lengths. No dimensions are inferred from code.
use super::super::operators::Infix;
use super::*;
pub(super) use crate::recursive::branch::lists::Operand;
use crate::recursive::branch::lists::{Dense, Linear, Op as ListOp};
use lists::RowShape;

#[derive(Clone, Copy)]
pub(super) enum Function {
    Vec,
    Mat,
    Dot,
    QrUpdate,
    QrRows(Operand),
    Right(Operand),
}

impl Function {
    pub(super) fn lookup(name: &str) -> Option<Self> {
        match name {
            "vec" => Some(Self::Vec),
            "mat" => Some(Self::Mat),
            "dot" => Some(Self::Dot),
            "qr_update" => Some(Self::QrUpdate),
            _ => None,
        }
    }
}

// The caller resolves the annotation's owner before treating it as dense.
pub(super) fn matrix_head(ty: &Node) -> Option<bool> {
    match identifier_token(&ty.green(), ty.kind())? {
        "vec" => Some(false),
        "mat" => Some(true),
        _ => None,
    }
}

pub(super) fn checked_operand(arg: Data, matrix: bool, site: &Node) -> Check<Data> {
    if matches!(&arg, Data::Dense(v) if v.rows.is_some() == matrix) || matches!(arg, Data::Never(_))
    {
        Ok(arg)
    } else {
        Err(mismatch(site))
    }
}

fn columns(widths: usize, data: usize) -> lists::Columns {
    lists::Columns {
        shape: RowShape::List(Rc::new(RowShape::Leaf)),
        slots: Rc::from([widths, data]),
    }
}

// Even with no elements a sum produces a zero.
fn sum_type(a: Operand, b: Operand) -> Expr {
    Expr::Select(
        vec![(
            Expr::Literal(Value::Bit(false)),
            Expr::Literal(Value::Num(0.into())),
        )],
        Box::new(lists::center(&[a.data, b.data])),
    )
}

impl Driver<'_> {
    pub(super) fn numeric(&mut self, f: Function, arg: Data, site: &Node) -> Check<Data> {
        use self::Function::{Mat, QrRows, QrUpdate};
        let rows_of_scalars =
            |shape: &RowShape| matches!(shape, RowShape::List(item) if **item == RowShape::Leaf);
        let value = match (f, self.list_input(arg)) {
            (Function::Vec, Data::Sequence(data)) => Operand { data, rows: None },
            (Mat | QrUpdate | QrRows(_), Data::Columns(xs)) if rows_of_scalars(&xs.shape) => {
                let [rows, data] = *xs else {
                    return Err(mismatch(site));
                };
                Operand {
                    data,
                    rows: Some(rows),
                }
            }
            (Mat | QrUpdate | QrRows(_), Data::Sequence(data)) if self.general_empty(data) => {
                let rows = self.emit_list(
                    ListOp::Pack(Vec::new()),
                    Expr::Literal(Value::Num(0.into())),
                );
                Operand {
                    data,
                    rows: Some(rows),
                }
            }
            (Function::Dot, Data::Dense(a)) if a.rows.is_none() => {
                return Ok(Data::Numeric(Function::Right(a)));
            }
            (Function::Right(a), Data::Dense(b)) if b.rows.is_none() => {
                self.weak.ties.push((a.data, b.data));
                let ty = sum_type(a, b);
                let v = self.element(ListOp::from(Dense::Dot(a.data, b.data)), ty);
                return Ok(Data::Inferred(v, None));
            }
            _ => return Err(mismatch(site)),
        };
        if matches!(f, QrUpdate | QrRows(_)) {
            let input = Operand {
                data: self.pin_list(value.data, Base::Float, site)?,
                ..value
            };
            let QrRows(state) = f else {
                return Ok(Data::Numeric(QrRows(input)));
            };
            let widths = state.rows.ok_or_else(|| mismatch(site))?;
            let data = self.emit_list(
                ListOp::from(Dense::QrUpdate(state, input)),
                Expr::Literal(Value::float(0.0)),
            );
            let data = self.pin_list(data, Base::Float, site)?;
            return Ok(Data::Columns(columns(widths, data)));
        }
        let data = self.emit_list(
            ListOp::from(Dense::Build(value)),
            Expr::Read(value.data + 1),
        );
        self.list_links.push((value.data, data));
        Ok(Data::Dense(Operand { data, ..value }))
    }

    pub(super) fn dense_binary(
        &mut self,
        a: Operand,
        op: Infix,
        b: Operand,
        site: &Node,
    ) -> Check<Data> {
        let (op, rows) = match (op, a.rows, b.rows) {
            (Infix::Add | Infix::Sub, x, y) if x.is_some() == y.is_some() => (
                if op == Infix::Add {
                    Linear::Add
                } else {
                    Linear::Sub
                },
                x,
            ),
            (Infix::Mul, Some(left), right) => {
                let rows = right.map(|right| {
                    self.emit_list(
                        ListOp::from(Dense::Widths(left, right)),
                        Expr::Literal(Value::Num(0.into())),
                    )
                });
                (Linear::Mul, rows)
            }
            _ => return Err(mismatch(site)),
        };
        let ty = if matches!(op, Linear::Mul) {
            sum_type(a, b)
        } else {
            lists::center(&[a.data, b.data])
        };
        let data = self.emit_list(ListOp::from(Dense::Binary(op, a, b)), ty);
        self.weak.ties.extend([(data, a.data), (data, b.data)]);
        Ok(Data::Dense(Operand { data, rows }))
    }

    pub(super) fn expect_dense(&mut self, v: Operand, ty: &Node, site: &Node) -> Check<Data> {
        if identifier(ty)? != if v.rows.is_some() { "mat" } else { "vec" } {
            return Err(mismatch(site));
        }
        let target = self.annotation_scalar_element(ty)?;
        if !matches!(target, Base::Int | Base::Rat | Base::Float) {
            return Err(mismatch(site));
        }
        let data = self.pin_list(v.data, target, site)?;
        Ok(Data::Dense(Operand { data, ..v }))
    }

    pub(super) fn show_dense(&mut self, v: Operand, mode: product::Rendering) -> Expr {
        let (name, body) = if let Some(rows) = v.rows {
            let columns = columns(rows, v.data);
            ("mat ", self.show_columns(&columns, mode))
        } else {
            (
                "vec ",
                self.list_show(v.data, mode != product::Rendering::Display),
            )
        };
        product::join(vec![product::text(name), body].into_iter())
    }
}
