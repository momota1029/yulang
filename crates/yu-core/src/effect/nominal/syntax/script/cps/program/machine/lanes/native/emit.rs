//! Keep binary64 values in floating-point registers, including the
//! loop edges. The public call still takes and returns untyped words.
use super::*;
use cranelift_codegen::ir::{Type, condcodes::FloatCC, immediates::Ieee64, types::F64};

impl Kind {
    pub(in super::super) fn ty(self) -> Type {
        if self == Kind::Real { F64 } else { I64 }
    }
}

pub(in super::super) struct Values {
    pub(super) slots: [Option<Reg>; 256],
    pub(super) columns: SmallVec<[Reg; 4]>,
    pub(super) at_exit: bool,
}

impl Values {
    pub(in super::super) fn new(code: &Kernel) -> Self {
        // No comparison or arithmetic operation can observe a NaN's
        // sign or payload. If every real result comes from arithmetic,
        // canonicalize once at the store. A branch or carried field
        // that can return original bits requires the stricter path.
        let at_exit = code.nodes.iter().all(|n| {
            !n.exposed || matches!(n.op, Expr::Binary(..) | Expr::Float(_) | Expr::Choose(..))
        });
        Self {
            slots: [None; 256],
            columns: SmallVec::new(),
            at_exit,
        }
    }

    pub(in super::super) fn result(
        &self,
        f: &mut FunctionBuilder,
        code: &Kernel,
        id: Slot,
    ) -> Option<Reg> {
        let v = self.slots[id as usize]?;
        Some(
            if self.at_exit && code.nodes[id as usize].kind == Kind::Real {
                canonical(f, v)
            } else {
                v
            },
        )
    }
}

// Emit immutable environment reads once, row expressions at the
// outer header, then only the remaining operations per element.
// Every input has already been defined in a dominating block.
#[derive(Clone, Copy)]
pub(in super::super) enum Phase {
    Entry(Reg),
    Row(Reg),
    Element { header: Block, item: Reg },
}

impl Phase {
    pub(in super::super) fn emit(
        self,
        f: &mut FunctionBuilder,
        fail: Block,
        code: &Kernel,
        values: &mut Values,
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
            let val = |i: Slot| values.slots[i as usize];
            let value = match node.op {
                Expr::Seed(_) | Expr::Item => {
                    let Self::Element { header, item } = self else {
                        return None;
                    };
                    if let Expr::Seed(k) = node.op {
                        *f.block_params(header).get(k as usize + 1)?
                    } else if node.kind == Kind::Real {
                        f.ins().bitcast(F64, MemFlagsData::new(), item)
                    } else {
                        item
                    }
                }
                Expr::Column(i) => {
                    let Self::Element { header, .. } = self else {
                        return None;
                    };
                    let offset = f.block_params(header)[0];
                    let ptr = address(f, *values.columns.get(i as usize)?, offset);
                    f.ins().load(node.kind.ty(), MemFlagsData::new(), ptr, 0)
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
                        .load(node.kind.ty(), MemFlagsData::new(), env, i32::from(i) * 8)
                }
                Expr::Capture(_) => return None,
                Expr::Fixed(x) if node.kind == Kind::Real => {
                    f.ins().f64const(Ieee64::with_bits(x as u64))
                }
                Expr::Fixed(x) => f.ins().iconst(I64, x),
                Expr::Binary(op, x, y) => {
                    if code.nodes[x as usize].kind == Kind::Real {
                        float(f, op, val(x)?, val(y)?, node.exposed && !values.at_exit)
                    } else {
                        integer(f, fail, op, val(x)?, val(y)?)?
                    }
                }
                Expr::Math(method, x, y) => {
                    // A fixed address in this executable, never derived from
                    // the program's arguments. All native entry points use
                    // the platform calling convention on a 64-bit host.
                    let mut sig = cranelift_codegen::ir::Signature::new(f.func.signature.call_conv);
                    sig.params.extend([F64; 2].map(AbiParam::new));
                    sig.returns.push(AbiParam::new(F64));
                    let sig = f.import_signature(sig);
                    let callee = f.ins().iconst(I64, method.function() as usize as i64);
                    let call = f.ins().call_indirect(sig, callee, &[val(x)?, val(y)?]);
                    f.inst_results(call)[0]
                }
                Expr::DivideInt(op, x, y) => divide(f, fail, op, val(x)?, val(y)?),
                // On x86-64, Cranelift lowers scalar float selects to
                // a branch. Select the bits with an integer conditional
                // move instead. Both arms are already available here.
                #[cfg(target_arch = "x86_64")]
                Expr::Choose(c, x, y) if node.kind == Kind::Real => {
                    let x = f.ins().bitcast(I64, MemFlagsData::new(), val(x)?);
                    let y = f.ins().bitcast(I64, MemFlagsData::new(), val(y)?);
                    let bits = f.ins().select(val(c)?, x, y);
                    f.ins().bitcast(F64, MemFlagsData::new(), bits)
                }
                Expr::Choose(c, x, y) => f.ins().select(val(c)?, val(x)?, val(y)?),
                Expr::Not(x) => f.ins().bxor_imm_u(val(x)?, 1),
                Expr::Float(x) => exact_float(f, fail, val(x)?),
                Expr::Check(x, expected) => {
                    let bad = f
                        .ins()
                        .icmp_imm_s(IntCC::NotEqual, val(x)?, i64::from(expected));
                    reject(f, fail, bad);
                    val(x)?
                }
            };
            values.slots[i] = Some(value);
        }
        Some(())
    }
}

// V::exact_real accepts every signed integer in [-2^53, 2^53].
// Wrapping addition moves just that interval to [0, 2^54].
pub(in super::super::super) fn outside_exact_real(f: &mut FunctionBuilder, x: Reg) -> Reg {
    let shifted = f.ins().iadd_imm_s(x, 1 << 53);
    f.ins()
        .icmp_imm_u(IntCC::UnsignedGreaterThan, shifted, 1 << 54)
}

pub(in super::super::super) fn exact_float(f: &mut FunctionBuilder, fail: Block, x: Reg) -> Reg {
    let bad = outside_exact_real(f, x);
    reject(f, fail, bad);
    f.ins().fcvt_from_sint(F64, x)
}

// RegisterLoops.miss. Only the I64 literal itself is a guarantee across
// calls. A value loaded from a slot can change when we reuse this code.
fn safe_divisor(f: &FunctionBuilder, y: Reg) -> bool {
    use cranelift_codegen::ir::{InstructionData, Opcode};

    let dfg = &f.func.dfg;
    if dfg.value_type(y) == I64
        && let Some(inst) = dfg.value_def(y).inst()
        && let InstructionData::UnaryImm {
            opcode: Opcode::Iconst,
            imm,
        } = dfg.insts[inst]
    {
        return !matches!(imm.bits(), 0 | -1);
    }
    false
}

pub(in super::super::super) fn divide(
    f: &mut FunctionBuilder,
    fail: Block,
    op: real::IntegerDivision,
    x: Reg,
    y: Reg,
) -> Reg {
    // Signed division may trap even when its result will be discarded.
    if !safe_divisor(f, y) {
        let zero = f.ins().icmp_imm_s(IntCC::Equal, y, 0);
        let min = f.ins().icmp_imm_s(IntCC::Equal, x, i64::MIN);
        let minus_one = f.ins().icmp_imm_s(IntCC::Equal, y, -1);
        let overflow = f.ins().band(min, minus_one);
        let bad = f.ins().bor(zero, overflow);
        reject(f, fail, bad);
    }
    match op {
        real::IntegerDivision::Quotient => f.ins().sdiv(x, y),
        real::IntegerDivision::Remainder => f.ins().srem(x, y),
    }
}

pub(in super::super::super) fn reject(f: &mut FunctionBuilder, fail: Block, test: Reg) {
    let next = f.create_block();
    f.ins().brif(test, fail, &[], next, &[]);
    f.switch_to_block(next);
}

pub(in super::super::super) fn integer(
    f: &mut FunctionBuilder,
    fail: Block,
    op: Arithmetic,
    x: Reg,
    y: Reg,
) -> Option<Reg> {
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

pub(in super::super::super) fn float(
    f: &mut FunctionBuilder,
    op: Arithmetic,
    x: Reg,
    y: Reg,
    normalize: bool,
) -> Reg {
    use Arithmetic::*;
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
    if normalize { canonical(f, z) } else { z }
}

fn canonical(f: &mut FunctionBuilder, z: Reg) -> Reg {
    let unordered = f.ins().fcmp(FloatCC::Unordered, z, z);
    let nan = f.ins().f64const(Ieee64::with_bits(f64::NAN.to_bits()));
    f.ins().select(unordered, nan, z)
}
