//! Closed integer operators under the bundled prelude. A symbol with a
//! different definition is not evidence of the same arithmetic or order.
use super::*;
use crate::effect::nominal::syntax::operators::Infix;
use crate::recursive::branch::primitive::Op;

pub(in super::super) fn checked(lib: &Prelude) -> Option<HashMap<String, Arc<Scheme>>> {
    const CHECKED: &[IntegerFunction] = include!(concat!(env!("OUT_DIR"), "/integer_functions.rs"));
    if CHECKED.is_empty() || !lib.standard_num || !lib.standard_cmp {
        return None;
    }
    lib.num_contract().ok()?;
    lib.cmp_contract().ok()?;
    let mut functions = HashMap::with_capacity(CHECKED.len());
    for f in CHECKED {
        functions.insert(f.name.to_owned(), f.scheme(lib)?);
    }
    Some(functions)
}

type Span = (u32, u32);

struct IntegerFunction {
    name: &'static str,
    op: Operation,
    body: Span,
    operands: [(&'static str, Span); 2],
}

enum Operation {
    Builtin(&'static str),
    Binary(&'static str, Infix, Option<(Span, Span)>),
}

impl IntegerFunction {
    fn scheme(&self, lib: &Prelude) -> Option<Arc<Scheme>> {
        let output = match self.op {
            Operation::Builtin(name) => {
                let op @ (Op::IntDiv | Op::IntMod) = Op::resolve(name)? else {
                    return None;
                };
                let (inputs, output) = op.signature();
                if inputs != [Base::Int; 2] || output != [Base::Int] {
                    return None;
                }
                Base::Int
            }
            Operation::Binary(symbol, op, negate) => {
                if lib.infix.get(symbol) != Some(&op)
                    || (negate.is_some() && !lib.not.contains("not"))
                {
                    return None;
                }
                match op {
                    Infix::Less | Infix::Greater | Infix::Eq => Base::Bool,
                    Infix::Add | Infix::Sub | Infix::Mul if negate.is_none() => Base::Int,
                    _ => return None,
                }
            }
        };
        use graph::representations::Bindings;
        let dispatch = match self.op {
            Operation::Builtin(_) => Bindings::primitive(self.body, &self.operands, Base::Int),
            Operation::Binary(_, op, negate) => {
                Bindings::integer_binary(self.body, &self.operands, op, negate, output)
            }
        };
        Some(Scheme::checked_scalar(&[Base::Int; 2], output, dispatch))
    }
}
