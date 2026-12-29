//! Stable four-row selection. Each set bit contributes both halves of
//! one word to the front of the permutation. Ignore the unused lanes.
use super::*;
use std::arch::x86_64::*;

const ORDER: [[i32; 8]; 16] = {
    let mut order = [[0; 8]; 16];
    let mut mask = 0;
    while mask < 16 {
        let (mut at, mut i) = (0, 0);
        while i < 4 {
            if mask & (1 << i) != 0 {
                order[mask][at] = 2 * i;
                order[mask][at + 1] = 2 * i + 1;
                at += 2;
            }
            i += 1;
        }
        mask += 1;
    }
    order
};

#[target_feature(enable = "avx2,popcnt")]
pub(super) fn run(mut rows: Rows<'_>, mut test: Threshold<'_>) {
    let (chunks, tail) = test.xs.as_chunks::<4>();
    let y = _mm256_set1_epi64x(test.limit);
    let r = _mm256_castsi256_pd(y);
    match (test.kind, test.op) {
        (Kind::Int, Arithmetic::Eq) => copy(&mut rows, chunks, |x| _mm256_cmpeq_epi64(x, y)),
        (Kind::Int, Arithmetic::Less) => copy(&mut rows, chunks, |x| _mm256_cmpgt_epi64(y, x)),
        (Kind::Int, Arithmetic::Greater) => copy(&mut rows, chunks, |x| _mm256_cmpgt_epi64(x, y)),
        (Kind::Real, Arithmetic::Eq) => copy(&mut rows, chunks, |x| {
            _mm256_castpd_si256(_mm256_cmp_pd::<_CMP_EQ_OQ>(_mm256_castsi256_pd(x), r))
        }),
        (Kind::Real, Arithmetic::Less) => copy(&mut rows, chunks, |x| {
            _mm256_castpd_si256(_mm256_cmp_pd::<_CMP_LT_OQ>(_mm256_castsi256_pd(x), r))
        }),
        (Kind::Real, Arithmetic::Greater) => copy(&mut rows, chunks, |x| {
            _mm256_castpd_si256(_mm256_cmp_pd::<_CMP_GT_OQ>(_mm256_castsi256_pd(x), r))
        }),
        _ => unreachable!("numeric comparison"),
    }
    if !tail.is_empty() {
        let n = chunks.len() * 4;
        rows.first += n as i64;
        rows.values = rows.values.map(|xs| &xs[n..]);
        test.xs = tail;
        rows.scalar(test);
    }
}

#[inline]
#[target_feature(enable = "avx2,popcnt")]
fn copy(rows: &mut Rows<'_>, chunks: &[[i64; 4]], compare: impl Fn(__m256i) -> __m256i) {
    let prefix = rows.dst.len();
    let dst = rows.dst.spare_capacity_mut();
    let flip = if rows.truth & 1 != 0 { 15 } else { 0 };
    let values = rows.values.map(|xs| xs.as_chunks::<4>().0);
    let mut count = 0;
    for (i, &xs) in chunks.iter().enumerate() {
        // SAFETY: these bit casts use initialized, equally sized
        // arrays and registers for which every bit pattern is valid.
        let x = unsafe { std::mem::transmute::<[i64; 4], __m256i>(xs) };
        let passed = _mm256_movemask_pd(_mm256_castsi256_pd(compare(x)));
        let mask = (passed ^ flip) as usize;
        // SAFETY: as for x. A value is copied in integer lanes to
        // preserve NaNs and the sign bit of zero.
        let order = unsafe { std::mem::transmute::<[i32; 8], __m256i>(ORDER[mask]) };
        let words = match values {
            Some(source) => unsafe { std::mem::transmute::<[i64; 4], __m256i>(source[i]) },
            None => _mm256_add_epi64(
                _mm256_set1_epi64x(rows.first + (4 * i) as i64),
                _mm256_setr_epi64x(0, 1, 2, 3),
            ),
        };
        let selected = _mm256_permutevar8x32_epi32(words, order);
        // SAFETY: the permutation initializes all four words.
        let words = unsafe { std::mem::transmute::<__m256i, [i64; 4]>(selected) };
        dst[count..count + 4].write_copy_of_slice(&words);
        count += mask.count_ones() as usize;
    }
    // SAFETY: each checked four-word write starts at count and adds
    // at most four initialized words. It never touches the saved prefix.
    unsafe { rows.dst.set_len(prefix + count) };
}
