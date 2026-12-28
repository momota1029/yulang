//! A backwards source supplies the last four remaining words,
//! reversed within the register. There is no reordered temporary list.
use super::*;
use std::arch::x86_64::*;

#[target_feature(enable = "avx2")]
pub(super) fn run<const X: bool, const Y: bool>(
    op: Arithmetic,
    left: &[i64],
    right: &[i64],
    out: &mut Vec<i64>,
) {
    use Arithmetic::*;
    // Select the operator once. All groups execute the same
    // arithmetic on independent operands with a single rounding.
    match op {
        Add => pairs::<X, Y>(left, right, out, |x, y| _mm256_add_pd(x, y)),
        Sub => pairs::<X, Y>(left, right, out, |x, y| _mm256_sub_pd(x, y)),
        Mul => pairs::<X, Y>(left, right, out, |x, y| _mm256_mul_pd(x, y)),
        Div => pairs::<X, Y>(left, right, out, |x, y| _mm256_div_pd(x, y)),
        _ => unreachable!("a comparison returns a bit"),
    }
}

#[target_feature(enable = "avx2")]
fn pairs<const X: bool, const Y: bool>(
    left: &[i64],
    right: &[i64],
    out: &mut Vec<i64>,
    operate: impl Fn(__m256d, __m256d) -> __m256d,
) {
    fn groups(xs: &[i64], back: bool) -> &[[i64; 4]] {
        if back {
            xs.as_rchunks::<4>().1
        } else {
            xs.as_chunks::<4>().0
        }
    }
    let xs = groups(left, X);
    let ys = groups(right, Y);
    assert_eq!(xs.len(), ys.len());
    let read = |xs: &[[i64; 4]], i: usize, back| {
        let words = xs[if back { xs.len() - 1 - i } else { i }];
        // SAFETY: four initialized words, valid in either representation.
        let v = unsafe { std::mem::transmute::<[i64; 4], __m256d>(words) };
        if back {
            _mm256_permute4x64_pd::<0x1b>(v)
        } else {
            v
        }
    };
    let start = out.len();
    let written = 4 * xs.len();
    let (dst, _) = out.spare_capacity_mut()[..written].as_chunks_mut::<4>();
    for (i, row) in dst.iter_mut().enumerate() {
        let x = read(xs, i, X);
        let y = read(ys, i, Y);
        let z = operate(x, y);
        // Arithmetic::real canonicalizes every NaN, including 0/0.
        let nan = _mm256_cmp_pd::<_CMP_UNORD_Q>(z, z);
        let value = _mm256_blendv_pd(z, _mm256_set1_pd(f64::NAN), nan);
        // SAFETY: every bit pattern is a valid array of four i64s.
        let words = unsafe { std::mem::transmute::<__m256d, [i64; 4]>(value) };
        row.write_copy_of_slice(&words);
    }
    // SAFETY: the checked spare slice contains exactly 'written'
    // words. The loop initializes all four words of every group.
    unsafe { out.set_len(start + written) };
}
