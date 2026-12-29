//! Up to eight ASCII bytes, right-aligned in an integer. Validate the
//! whole word before combining its digits in pairs.
use super::POWERS;

#[inline(always)]
pub(super) fn parse(bytes: &[u8]) -> Option<f64> {
    let n = bytes.len();
    if n == 0 || n > 8 {
        return None;
    }
    let first = bytes[0];
    if n == 1 {
        return first.is_ascii_digit().then(|| f64::from(first - b'0'));
    }
    // The overlapping reads agree byte for byte. Exclude the sign.
    let word = if n >= 4 {
        let a = u32::from_be_bytes(*bytes.first_chunk()?);
        let b = u32::from_be_bytes(*bytes.last_chunk()?);
        (u64::from(a) << (8 * (n - 4))) | u64::from(b)
    } else {
        let a = u16::from_be_bytes(*bytes.first_chunk()?);
        let b = u16::from_be_bytes(*bytes.last_chunk()?);
        (u64::from(a) << (8 * (n - 2))) | u64::from(b)
    };
    self::word(n, first, word)
}

// Only the last n bytes belong to the field. They may include a sign.
#[inline(always)]
pub(super) fn word(n: usize, first: u8, word: u64) -> Option<f64> {
    debug_assert!((2..=8).contains(&n));
    let negative = first == b'-';
    let len = n - usize::from(negative | (first == b'+'));
    let digits = (word ^ 0x3030_3030_3030_3030) & (u64::MAX >> (8 * (8 - len)));

    // Digit bytes are now 0..9. Adding 0x76 sets the high bit for
    // 10..127. Preserve existing high bits. A carry can only come from
    // an invalid high byte, which itself fails the dot test.
    let bad = (digits | digits.wrapping_add(0x7676_7676_7676_7676)) & 0x8080_8080_8080_8080;
    let x = if bad == 0 {
        f64::from(integer(digits))
    } else {
        let places = bad.trailing_zeros() / 8;
        let shift = places * 8;
        if len == 1 || !bad.is_power_of_two() || (digits >> shift) as u8 != (b'.' ^ b'0') {
            return None;
        }
        // Remove the dot. Lower bytes are the fractional digits.
        let low = (1_u64 << shift) - 1;
        let joined = ((digits >> 8) & !low) | (digits & low);
        // Both operands are exact. The division rounds only once.
        f64::from(integer(joined)) / POWERS[places as usize]
    };
    // Set the sign independently of the magnitude, including zero.
    Some(f64::from_bits(x.to_bits() | (u64::from(negative) << 63)))
}

#[inline(always)]
fn integer(digits: u64) -> u32 {
    // Each byte sums 10 times its digit and its right neighbor, at most
    // 99. Select disjoint pairs a,b,c,d from most to least significant.
    let pairs = digits.wrapping_mul(10 + (1 << 8));
    const MASK: u64 = 0x0000_00ff_0000_00ff;
    let ac = (pairs >> 24) & MASK;
    let bd = (pairs >> 8) & MASK;
    // The high halves give a*10^6 + c*100 and b*10^4 + d. Discard
    // products above bit 63. The low sum c*10^6 + d*10^4 is below
    // 10^8, so it cannot carry into the result.
    let left = ac.wrapping_mul((100 << 32) + 1_000_000);
    let right = bd.wrapping_mul((1 << 32) + 10_000);
    ((left + right) >> 32) as u32
}
