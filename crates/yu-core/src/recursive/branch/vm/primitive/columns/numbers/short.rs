//! Up to eight ASCII bytes, right-aligned in an integer. Each byte
//! starts as one decimal digit. Combining adjacent pairs twice leaves
//! two four-digit numbers. No carry crosses a lane for valid digits.
use super::POWERS;

#[inline(always)]
pub(super) fn parse(bytes: &[u8]) -> Option<f64> {
    let n = bytes.len();
    if n == 0 || n > 8 {
        return None;
    }
    let first = bytes[0];
    let negative = first == b'-';
    let len = n - usize::from(negative | (first == b'+'));
    if len == 0 {
        return None;
    }
    // The overlapping reads agree byte for byte. Exclude the sign.
    let word = if n >= 4 {
        let a = u32::from_be_bytes(*bytes.first_chunk()?);
        let b = u32::from_be_bytes(*bytes.last_chunk()?);
        (u64::from(a) << (8 * (n - 4))) | u64::from(b)
    } else if n >= 2 {
        let a = u16::from_be_bytes(*bytes.first_chunk()?);
        let b = u16::from_be_bytes(*bytes.last_chunk()?);
        (u64::from(a) << (8 * (n - 2))) | u64::from(b)
    } else {
        u64::from(first)
    };
    let mut digits = (word ^ 0x3030_3030_3030_3030) & (u64::MAX >> (8 * (8 - len)));

    // Digit bytes are now 0..9. Adding 0x76 sets the high bit for
    // 10..127. Preserve existing high bits. A carry can only come from
    // an invalid high byte, which itself fails the dot test.
    let bad = (digits | digits.wrapping_add(0x7676_7676_7676_7676)) & 0x8080_8080_8080_8080;
    let places = if bad == 0 {
        0
    } else {
        let shift = bad.trailing_zeros() - 7;
        if len == 1 || !bad.is_power_of_two() || (digits >> shift) as u8 != (b'.' ^ b'0') {
            return None;
        }
        // Remove the dot. Lower bytes are the fractional digits.
        let low = (1_u64 << shift) - 1;
        digits = ((digits >> 8) & !low) | (digits & low);
        shift / 8
    };
    const EVEN: u64 = 0x00ff_00ff_00ff_00ff;
    const PAIRS: u64 = 0x0000_ffff_0000_ffff;
    let pairs = ((digits >> 8) & EVEN) * 10 + (digits & EVEN);
    let blocks = ((pairs >> 16) & PAIRS) * 100 + (pairs & PAIRS);
    let significand = (blocks >> 32) as u32 * 10_000 + blocks as u32;
    // Exact operands and a single rounding, including negative zero.
    let x = f64::from(significand) / POWERS[places as usize];
    Some(if negative { -x } else { x })
}
