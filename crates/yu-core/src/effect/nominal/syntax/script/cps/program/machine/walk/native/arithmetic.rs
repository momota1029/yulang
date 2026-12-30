//! Match Word::binary on the tags reached by this path. The same compiled
//! callback can see different numeric representations on a later invocation.
use super::*;
use cranelift_codegen::ir::types::F64;

pub(super) fn binary(
    f: &mut FunctionBuilder,
    fail: Block,
    op: Arithmetic,
    a: Pair,
    b: Pair,
) -> Option<Pair> {
    use Arithmetic::*;
    let compare = matches!(op, Eq | Less | Greater);
    let both = |f: &mut FunctionBuilder, tag| {
        let x = f.ins().icmp_imm_s(IntCC::Equal, a.tag, tag);
        let y = f.ins().icmp_imm_s(IntCC::Equal, b.tag, tag);
        f.ins().band(x, y)
    };
    let ints = both(f, INT);
    let join = if matches!(op, Div) {
        // Division of integers may produce a rational. It is not the
        // checked quotient or remainder operation in Step::Divide.
        emit::reject(f, fail, ints);
        None
    } else {
        let whole = if matches!(op, Eq) {
            let bits = both(f, BIT);
            f.ins().bor(ints, bits)
        } else {
            ints
        };
        let int = f.create_block();
        let real = f.create_block();
        let join = f.create_block();
        f.append_block_param(join, I64);
        f.append_block_param(join, I64);
        f.ins().brif(whole, int, &[], real, &[]);
        f.switch_to_block(int);
        let bits = emit::integer(f, fail, op, a.bits, b.bits)?;
        let tag = f.ins().iconst(I64, if compare { BIT } else { INT });
        f.ins().jump(join, &[tag.into(), bits.into()]);
        f.switch_to_block(real);
        Some(join)
    };
    // Both integers were already handled, so at least one operand must
    // be floating point if both conversions succeed.
    let x = real(f, fail, a);
    let y = real(f, fail, b);
    let value = emit::float(f, op, x, y, !compare);
    let bits = if compare {
        value
    } else {
        f.ins().bitcast(I64, MemFlagsData::new(), value)
    };
    let tag = f.ins().iconst(I64, if compare { BIT } else { FLOAT });
    if let Some(join) = join {
        f.ins().jump(join, &[tag.into(), bits.into()]);
        f.switch_to_block(join);
        let result = f.block_params(join);
        Some(Pair {
            tag: result[0],
            bits: result[1],
        })
    } else {
        Some(Pair { tag, bits })
    }
}

fn real(f: &mut FunctionBuilder, fail: Block, v: Pair) -> Reg {
    // V::exact_real accepts the closed interval [-2^53, 2^53]. Translate
    // it with wrapping addition for one unsigned bounds check.
    let float = f.ins().icmp_imm_s(IntCC::Equal, v.tag, FLOAT);
    let not_int = f.ins().icmp_imm_s(IntCC::NotEqual, v.tag, INT);
    let shifted = f.ins().iadd_imm_s(v.bits, 1 << 53);
    let large = f
        .ins()
        .icmp_imm_u(IntCC::UnsignedGreaterThan, shifted, 1 << 54);
    let invalid = f.ins().bor(not_int, large);
    let bad = f.ins().band_not(invalid, float);
    emit::reject(f, fail, bad);
    let converted = f.ins().fcvt_from_sint(F64, v.bits);
    let bits = f.ins().bitcast(I64, MemFlagsData::new(), converted);
    let selected = f.ins().select(float, v.bits, bits);
    f.ins().bitcast(F64, MemFlagsData::new(), selected)
}
