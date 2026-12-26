//! Four short decimal fields at a time. On any miss, replay these
//! four through the original converter, including its failure order.
use std::arch::x86_64::*;
use std::ops::Range;

#[target_feature(enable = "avx2")]
pub(super) fn convert(
    text: &str,
    mut spans: impl ExactSizeIterator<Item = Range<usize>>,
    one: impl Fn(Range<usize>) -> Option<(f64, bool)>,
) -> Vec<f64> {
    let mut out = Vec::with_capacity(spans.len());
    // Stop speculating on columns of long or exponential values.
    // An isolated miss (including a short first row) is fine.
    let mut missed = false;
    while spans.len() >= 4 {
        let fields = std::array::from_fn(|_| spans.next().unwrap());
        if let Some(xs) = parse(text.as_bytes(), &fields) {
            missed = false;
            out.extend_from_slice(&xs);
        } else {
            for field in fields {
                let Some((x, true)) = one(field) else {
                    return Vec::new();
                };
                out.push(x);
            }
            if missed {
                break;
            }
            missed = true;
        }
    }
    for field in spans {
        let Some((x, true)) = one(field) else {
            return Vec::new();
        };
        out.push(x);
    }
    out
}

#[inline]
#[target_feature(enable = "avx2")]
fn parse(text: &[u8], fields: &[Range<usize>; 4]) -> Option<[f64; 4]> {
    // Four right-aligned words in memory order. Mask all bytes of
    // neighboring fields as well as a single optional leading sign.
    let mut input = [0u64; 4];
    let mut lengths = [0u64; 4];
    for i in 0..4 {
        let field = &fields[i];
        input[i] = u64::from_le_bytes(*text.get(..field.end)?.last_chunk()?);
        lengths[i] = field.len() as u64;
    }
    // SAFETY: all four lanes are initialized and the same size as
    // the vector registers. No loads through raw pointers.
    let (raw, lengths) = unsafe {
        (
            std::mem::transmute::<[u64; 4], __m256i>(input),
            std::mem::transmute::<[u64; 4], __m256i>(lengths),
        )
    };
    let zero = _mm256_setzero_si256();
    let all = _mm256_set1_epi64x(-1);
    // (len - 1) mod 2^64 fits in three bits exactly for 1..=8.
    // Check the full length even though the vector shifts can wrap.
    let bad_width = _mm256_srli_epi64::<3>(_mm256_sub_epi64(lengths, _mm256_set1_epi64x(1)));
    let shifts = _mm256_slli_epi64::<3>(_mm256_sub_epi64(_mm256_set1_epi64x(8), lengths));
    // Only the low byte of each comparison is used (bit 3 for
    // the skip and bit 0 for the final sign).
    let first = _mm256_srlv_epi64(raw, shifts);
    let minus = _mm256_cmpeq_epi8(first, _mm256_set1_epi8(b'-' as i8));
    let plus = _mm256_cmpeq_epi8(first, _mm256_set1_epi8(b'+' as i8));
    let skip = _mm256_add_epi64(
        shifts,
        _mm256_and_si256(_mm256_or_si256(minus, plus), _mm256_set1_epi64x(8)),
    );
    let digits = _mm256_and_si256(
        _mm256_sllv_epi64(all, skip),
        _mm256_xor_si256(raw, _mm256_set1_epi8(b'0' as i8)),
    );
    let dots = _mm256_cmpeq_epi8(digits, _mm256_set1_epi8((b'.' ^ b'0') as i8));
    // A dot contributes 8 + the number of bytes to its right.
    // No dot gives 0, one gives 8..=15, two or more give at least 17.
    let marks = _mm256_sad_epu8(
        _mm256_and_si256(dots, _mm256_set1_epi64x(0x0809_0a0b_0c0d_0e0f)),
        zero,
    );
    let multiple = _mm256_srli_epi64::<4>(marks);
    // A bare sign skips 64 bits, a lone point skips 56 and adds 8.
    // With at least two bytes left the sum is at most 48 + 15.
    let empty = _mm256_cmpgt_epi64(_mm256_add_epi64(skip, marks), _mm256_set1_epi64x(63));
    // Negating a byte of ones makes the higher bytes 0xff and the
    // dot byte 0x01. Shift through the dot, leave the fraction in place.
    // Without a dot the mask must retain the whole word.
    let high = _mm256_sub_epi64(_mm256_cmpeq_epi64(dots, zero), dots);
    let joined = _mm256_blendv_epi8(_mm256_slli_epi64::<8>(digits), digits, high);
    let bad = _mm256_subs_epu8(joined, _mm256_set1_epi8(9));
    let invalid = _mm256_or_si256(
        _mm256_or_si256(bad_width, bad),
        _mm256_or_si256(multiple, empty),
    );
    if _mm256_testz_si256(invalid, all) == 0 {
        return None;
    }
    // Merge digits in pairs with weights [10,1], [100,1], [10000,1].
    // Each half fits in i16 (<=9999), and each result fits in i32.
    // Packing leaves two sums in the low 64 bits of each 128-bit half.
    let pairs = _mm256_maddubs_epi16(joined, _mm256_set1_epi16(0x010a));
    let halves = _mm256_madd_epi16(pairs, _mm256_set1_epi32(0x0001_0064));
    let packed = _mm256_packs_epi32(halves, zero);
    let sums = _mm256_madd_epi16(packed, _mm256_set1_epi32(0x0001_2710));
    let integers = _mm256_castsi256_si128(_mm256_permute4x64_epi64::<0xd8>(sums));
    // The low three bits of marks select the exact decimal scale.
    // Both operands are exact, with one rounding at division.
    // Each 10^k here is 2^k * 5^k with 5^k < 2^17. Its binary64
    // encoding has a zero low word. Select all four high words in
    // place with one permutation and restore the zero low words.
    let powers = _mm256_setr_epi32(
        scale_word(0),
        scale_word(1),
        scale_word(2),
        scale_word(3),
        scale_word(4),
        scale_word(5),
        scale_word(6),
        scale_word(7),
    );
    let high = _mm256_permutevar8x32_epi32(powers, marks);
    let divisor = _mm256_castsi256_pd(_mm256_slli_epi64::<32>(high));
    let scaled = _mm256_div_pd(_mm256_cvtepi32_pd(integers), divisor);
    let signed = _mm256_or_pd(scaled, _mm256_castsi256_pd(_mm256_slli_epi64::<63>(minus)));
    // SAFETY: both representations hold four initialized f64 lanes.
    Some(unsafe { std::mem::transmute::<__m256d, [f64; 4]>(signed) })
}

#[inline]
fn scale_word(places: usize) -> i32 {
    let bits = super::POWERS[places].to_bits();
    debug_assert_eq!(bits as u32, 0);
    (bits >> 32) as i32
}

#[cfg(test)]
mod tests {
    use super::super::{number, short};
    use super::*;

    #[test]
    fn each_lane_agrees_bitwise_with_scalar_for_every_byte_and_position() {
        if !std::is_x86_feature_detected!("avx2") {
            return;
        }
        // The prefixes include non-digits and a point. No prefix byte
        // can participate in sign detection, validation or scaling.
        let mut text = *b"....-0.0+++.1250.......799999999";
        let fields = [4..8, 10..16, 23..24, 24..32];
        for lane in 0..4 {
            for len in 1..=8 {
                let mut spans = fields.clone();
                let end = (lane + 1) * 8;
                spans[lane] = end - len..end;
                let saved = text;
                for seed in [b"12345678", b"-123.456", b"+1234567"] {
                    text[end - len..end].copy_from_slice(&seed[..len]);
                    for at in spans[lane].clone() {
                        for byte in 0..=255 {
                            text[at] = byte;
                            let expected: Option<Vec<_>> = spans
                                .iter()
                                .map(|s| short::parse(&text[s.clone()]).map(f64::to_bits))
                                .collect();
                            // SAFETY: AVX2 support was checked above.
                            let actual =
                                unsafe { parse(&text, &spans) }.map(|xs| xs.map(f64::to_bits));
                            assert_eq!(
                                actual.as_ref().map(|xs| xs.as_slice()),
                                expected.as_deref(),
                                "{text:?} {spans:?}"
                            );
                        }
                        text[at] = seed[at - (end - len)];
                    }
                }
                text = saved;
            }
        }
    }

    #[test]
    fn every_dot_mask_and_out_of_range_width_matches_the_scalar_path() {
        if !std::is_x86_feature_detected!("avx2") {
            return;
        }
        let mut text = *b"12345678999-.0+.1257.";
        let mut fields = [1..9, 11..14, 14..19, 19..21];
        for mask in 0..=255 {
            for i in 0..8 {
                text[i + 1] = if mask & (1 << i) == 0 { b'7' } else { b'.' };
            }
            let expected =
                short::parse(&text[1..9]).map(|v| [v, -0.0, 0.125, 7.0].map(f64::to_bits));
            // SAFETY: AVX2 support was checked above.
            let actual = unsafe { parse(&text, &fields) }.map(|xs| xs.map(f64::to_bits));
            assert_eq!(actual, expected, "dot mask {mask:08b}");
        }
        text[..9].fill(b'0');
        for field in [0..9, 9..9] {
            fields[0] = field;
            // SAFETY: AVX2 support was checked above.
            assert!(unsafe { parse(&text, &fields) }.is_none());
        }
    }

    #[test]
    fn mixed_batches_and_tails_replay_in_order_and_discard_failed_prefixes() {
        if !std::is_x86_feature_detected!("avx2") {
            return;
        }
        let text =
            "2 +.2 .0 -.0 12345678 7.0 0.250 -0 9e3 .005 20 -1 987654321 2 3 4 5 6 7 8 NA bad";
        let mut fields = Vec::new();
        let mut start = 0;
        for s in text.split(' ') {
            fields.push(start..start + s.len());
            start += s.len() + 1;
        }
        for n in 4..=fields.len() {
            let spans = fields[..n].iter().cloned();
            let one = |s: Range<usize>| number(&text[s]);
            let expected = super::super::required_with(spans.clone().map(Some), one).unwrap();
            // SAFETY: AVX2 support was checked above.
            let actual = unsafe { convert(text, spans, one) };
            assert!(
                actual
                    .iter()
                    .map(|x| x.to_bits())
                    .eq(expected.iter().map(|x| x.to_bits()))
            );
        }
    }
}
