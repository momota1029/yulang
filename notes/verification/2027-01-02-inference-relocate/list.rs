use super::*;
use crate::recursive::branch::lists::{Instruction, Op, Rendering, RowShape, RowWindow};

impl Encode<'_> {
    pub(super) fn operand(&mut self, v: dense::Operand) {
        self.read(v.data);
        self.bit(v.rows.is_some());
        if let Some(i) = v.rows {
            self.read(i)
        }
    }
    pub(super) fn list(&mut self, inst: &Instruction) -> Result<(), &'static str> {
        self.write(inst.to);
        self.text(format!("{:?}", inst.cast));
        match &inst.op {
            Op::Dense(kernel) => {
                use crate::recursive::branch::lists::Dense;
                self.tag("dense");
                let (op, base) = kernel.relocation_parts();
                self.num(base as usize);
                match op {
                    Dense::Build(a) => {
                        self.tag("build");
                        self.operand(a)
                    }
                    Dense::Widths(a, b) => self.list_reads("widths", &[a, b]),
                    Dense::Dot(a, b) => self.list_reads("dot", &[a, b]),
                    Dense::Binary(op, a, b) => {
                        self.tag("binary");
                        self.num(op as usize);
                        self.operand(a);
                        self.operand(b)
                    }
                    Dense::QrUpdate(a, b) => {
                        self.tag("qr-update");
                        self.operand(a);
                        self.operand(b)
                    }
                }
            }
            Op::Flatten(i) => self.list_reads("flatten", &[*i]),
            Op::Pack(xs) => self.list_reads("pack", xs),
            Op::PackFloats(xs) => self.list_reads("pack-floats", xs),
            Op::PackInts(xs) => self.list_reads("pack-ints", xs),
            Op::FlattenFloats(i) => self.list_reads("flatten-floats", &[*i]),
            Op::Texts(xs) => {
                self.tag("texts");
                self.num(xs.len());
                for s in xs.iter() {
                    self.text(s.to_string());
                }
            }
            Op::Alias(i) => self.list_reads("alias", &[*i]),
            Op::Trim {
                source,
                front,
                back,
            } => {
                self.tag("trim");
                self.read(*source);
                self.num(*front);
                self.num(*back);
            }
            Op::Half { source, right } => {
                self.tag("half");
                self.read(*source);
                self.bit(*right);
            }
            Op::Midpoint { lo, hi } => self.list_reads("midpoint", &[*lo, *hi]),
            Op::CheckedOffset { lo, hi, key } => {
                self.list_reads("checked-offset", &[*lo, *hi, *key])
            }
            Op::Range(a, b) => self.list_reads("range", &[*a, *b]),
            Op::Append(a, b) => self.list_reads("append", &[*a, *b]),
            Op::Concat(xs) => self.list_reads("concat", xs),
            Op::Lengths(xs) => self.list_reads("lengths", xs),
            Op::FieldPresence { source, present } => {
                self.tag("field-presence");
                self.read(*source);
                self.bit(*present);
            }
            Op::Select { test, yes, no } => self.list_reads("select", &[*test, *yes, *no]),
            Op::Read(xs, key) => self.list_reads("read", &[*xs, *key]),
            Op::Walk(xs, key) => self.list_reads("walk", &[*xs, *key]),
            Op::Segment {
                lengths,
                window,
                values,
            } => {
                self.list_reads("segment", lengths);
                match *window {
                    RowWindow::Item(i) => self.list_reads("item", &[i]),
                    RowWindow::Replace { index, with } => {
                        self.list_reads("replace", &[index, with])
                    }
                    RowWindow::Trim(front, back) => {
                        self.tag("trim");
                        self.num(front);
                        self.num(back);
                    }
                    RowWindow::Half(right) => {
                        self.tag("half");
                        self.bit(right);
                    }
                    RowWindow::Slice(lo, hi) => self.list_reads("slice", &[lo, hi]),
                }
                self.read(*values);
            }
            Op::Length(xs) => self.list_reads("length", &[*xs]),
            Op::Equal {
                left,
                right,
                columns,
                domain,
            } => {
                self.list_reads("equal", &[*left, *right]);
                self.bit(*columns);
                self.text(format!("{domain:?}"));
            }
            Op::Show(xs, quote) => {
                self.list_reads("show", &[*xs]);
                self.bit(*quote);
            }
            Op::ShowRows(columns, shape, rendering) => {
                self.list_reads("show-rows", columns);
                self.list_shape(shape);
                self.tag(match rendering {
                    Rendering::Display => "display",
                    Rendering::Argument => "argument",
                    Rendering::Debug => "debug",
                });
            }
            Op::Replace {
                source,
                index,
                item,
                widen,
            } => {
                self.list_reads("replace", &[*source, *index, *item]);
                self.text(format!("{widen:?}"));
            }
        }
        Ok(())
    }

    fn list_reads(&mut self, op: &'static str, slots: &[usize]) {
        self.tag(op);
        self.num(slots.len());
        for &i in slots {
            self.read(i);
        }
    }

    fn list_shape(&mut self, shape: &RowShape) {
        match shape {
            RowShape::Leaf => self.tag("leaf"),
            RowShape::Unit => self.tag("unit"),
            RowShape::Bytes => self.tag("bytes"),
            RowShape::Path => self.tag("path"),
            RowShape::Char => self.tag("char"),
            RowShape::Tuple(items) => {
                self.tag("tuple");
                self.num(items.len());
                for item in items.iter() {
                    self.list_shape(item);
                }
            }
            RowShape::Record(owner, fields) => {
                self.tag("record");
                self.bit(owner.is_some());
                if let Some(name) = owner {
                    self.text(name.clone());
                }
                self.num(fields.len());
                for (key, item) in fields.iter() {
                    self.text(key.clone());
                    self.list_shape(item);
                }
            }
            RowShape::List(item) => {
                self.tag("list");
                self.list_shape(item);
            }
            RowShape::Opt(item) => {
                self.tag("opt");
                self.list_shape(item);
            }
            RowShape::OptionalField(item) => {
                self.tag("optional-field");
                self.list_shape(item);
            }
        }
    }
}
