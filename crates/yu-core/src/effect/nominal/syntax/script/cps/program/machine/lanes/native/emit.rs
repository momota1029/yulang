//! All edges between operations carry 64-bit words. Binary64 results
//! are canonicalized at each operation, as in Arithmetic::real.
use super::*;
use cranelift_codegen::ir::{condcodes::FloatCC, types::F64};

// Emit immutable environment reads once, row expressions at the
// outer header, then only the remaining operations per element.
// Every input has already been defined in a dominating block.
#[derive(Clone, Copy)]
pub(super) enum Phase {
    Entry(Reg),
    Row(Reg),
    Element { header: Block, item: Reg },
}

impl Phase {
    pub(super) fn emit(
        self,
        f: &mut FunctionBuilder,
        fail: Block,
        code: &Kernel,
        values: &mut [Option<Reg>; 256],
    ) -> Option<()> {
        for (i, node) in code.nodes.iter().enumerate() {
            let body = node.uses.item || node.uses.seed;
            let active = match self {
                Self::Entry(_) => !body && !node.uses.row,
                Self::Row(_) => !body && node.uses.row,
                Self::Element { .. } => body,
            };
            if !active {
                continue;
            }
            let val = |i: Slot| values[i as usize];
            let value = match node.op {
                Expr::Seed(_) | Expr::Item => {
                    let Self::Element { header, item } = self else {
                        return None;
                    };
                    if let Expr::Seed(k) = node.op {
                        *f.block_params(header).get(k as usize + 1)?
                    } else {
                        item
                    }
                }
                Expr::Row => {
                    let Self::Row(row) = self else {
                        return None;
                    };
                    row
                }
                Expr::Capture(i) if (i as usize) < real::SLOTS => {
                    let Self::Entry(env) = self else {
                        return None;
                    };
                    f.ins()
                        .load(I64, MemFlagsData::new(), env, i32::from(i) * 8)
                }
                Expr::Capture(_) => return None,
                Expr::Fixed(x) => f.ins().iconst(I64, x),
                Expr::Binary(op, x, y) => {
                    if code.nodes[x as usize].kind == Kind::Real {
                        float(f, op, val(x)?, val(y)?)
                    } else {
                        integer(f, fail, op, val(x)?, val(y)?)?
                    }
                }
                Expr::Choose(c, x, y) => f.ins().select(val(c)?, val(x)?, val(y)?),
                Expr::Not(x) => f.ins().bxor_imm_u(val(x)?, 1),
                Expr::Float(x) => {
                    // Only signed integers between -2^53 and 2^53 take
                    // this path. The translated interval uses wrapping add.
                    let shifted = f.ins().iadd_imm_s(val(x)?, 1 << 53);
                    let too_big = f
                        .ins()
                        .icmp_imm_u(IntCC::UnsignedGreaterThan, shifted, 1 << 54);
                    reject(f, fail, too_big);
                    let v = f.ins().fcvt_from_sint(F64, val(x)?);
                    f.ins().bitcast(I64, MemFlagsData::new(), v)
                }
                Expr::Check(x, expected) => {
                    let bad = f
                        .ins()
                        .icmp_imm_s(IntCC::NotEqual, val(x)?, i64::from(expected));
                    reject(f, fail, bad);
                    val(x)?
                }
            };
            values[i] = Some(value);
        }
        Some(())
    }
}

fn reject(f: &mut FunctionBuilder, fail: Block, test: Reg) {
    let next = f.create_block();
    f.ins().brif(test, fail, &[], next, &[]);
    f.switch_to_block(next);
}

fn integer(f: &mut FunctionBuilder, fail: Block, op: Arithmetic, x: Reg, y: Reg) -> Option<Reg> {
    use Arithmetic::*;
    let (z, overflow) = match op {
        Add => f.ins().sadd_overflow(x, y),
        Sub => f.ins().ssub_overflow(x, y),
        Mul => f.ins().smul_overflow(x, y),
        Div => return None,
        Eq | Less | Greater => {
            let cc = match op {
                Less => IntCC::SignedLessThan,
                Greater => IntCC::SignedGreaterThan,
                _ => IntCC::Equal,
            };
            let b = f.ins().icmp(cc, x, y);
            return Some(f.ins().uextend(I64, b));
        }
    };
    reject(f, fail, overflow);
    Some(z)
}

fn float(f: &mut FunctionBuilder, op: Arithmetic, x: Reg, y: Reg) -> Reg {
    use Arithmetic::*;
    let x = f.ins().bitcast(F64, MemFlagsData::new(), x);
    let y = f.ins().bitcast(F64, MemFlagsData::new(), y);
    let z = match op {
        Add => f.ins().fadd(x, y),
        Sub => f.ins().fsub(x, y),
        Mul => f.ins().fmul(x, y),
        Div => f.ins().fdiv(x, y),
        Eq | Less | Greater => {
            let cc = match op {
                Less => FloatCC::LessThan,
                Greater => FloatCC::GreaterThan,
                _ => FloatCC::Equal,
            };
            let b = f.ins().fcmp(cc, x, y);
            return f.ins().uextend(I64, b);
        }
    };
    let unordered = f.ins().fcmp(FloatCC::Unordered, z, z);
    let bits = f.ins().bitcast(I64, MemFlagsData::new(), z);
    let nan = f.ins().iconst(I64, f64::NAN.to_bits() as i64);
    f.ins().select(unordered, nan, bits)
}
