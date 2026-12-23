//! All edges between operations carry 64-bit words. Binary64 results
//! are canonicalized at each operation, as in Arithmetic::real.
use super::*;
use cranelift_codegen::ir::{condcodes::FloatCC, types::F64};

pub(super) fn element(
    f: &mut FunctionBuilder,
    fail: Block,
    code: &Kernel,
    env: Reg,
    seed: Reg,
    row: Reg,
    item: Reg,
) -> Option<Reg> {
    let mut values = Vec::with_capacity(code.nodes.len());
    for node in &code.nodes {
        let val = |i: Slot| values[i as usize];
        let value = match node.op {
            Expr::Seed => seed,
            Expr::Item => item,
            Expr::Row => row,
            Expr::Capture(i) if (i as usize) < real::SLOTS => {
                f.ins()
                    .load(I64, MemFlagsData::new(), env, i32::from(i) * 8)
            }
            Expr::Capture(_) => return None,
            Expr::Fixed(x) => f.ins().iconst(I64, x),
            Expr::Binary(op, x, y) => {
                if code.nodes[x as usize].kind == Kind::Real {
                    float(f, op, val(x), val(y))
                } else {
                    integer(f, fail, op, val(x), val(y))?
                }
            }
            Expr::Choose(c, x, y) => f.ins().select(val(c), val(x), val(y)),
            Expr::Not(x) => f.ins().bxor_imm_u(val(x), 1),
            Expr::Float(x) => {
                // Only signed integers between -2^53 and 2^53 take
                // this path. The translated interval uses wrapping add.
                let shifted = f.ins().iadd_imm_s(val(x), 1 << 53);
                let too_big = f
                    .ins()
                    .icmp_imm_u(IntCC::UnsignedGreaterThan, shifted, 1 << 54);
                reject(f, fail, too_big);
                let v = f.ins().fcvt_from_sint(F64, val(x));
                f.ins().bitcast(I64, MemFlagsData::new(), v)
            }
            Expr::Check(x, expected) => {
                let bad = f
                    .ins()
                    .icmp_imm_s(IntCC::NotEqual, val(x), i64::from(expected));
                reject(f, fail, bad);
                val(x)
            }
        };
        values.push(value);
    }
    values.get(code.output as usize).copied()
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
