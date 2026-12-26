//! FieldBoundary and NestedColumns.sizes. On an unquoted ASCII grid
//! with no trimming or skipped rows, each field begins just after
//! the previous delimiter. Retain one shared boundary per field.
use super::{FieldRanges, Rectangle};

// A miss retries the normal reader, including its handling of blank
// rows. Only speculate once there is a full 4 KiB sample.
pub(super) fn read(text: &str, sep: u8) -> Option<Rectangle> {
    let bytes = text.as_bytes();
    if bytes.len() < 4096 || bytes.len() >= u32::MAX as usize || matches!(sep, b'\n' | b'\r' | b'"')
    {
        return None;
    }
    let mut starts = vec![0u32];
    let mut row = 0;
    let mut width = 0;
    let mut emit = |starts: &mut Vec<u32>, end: usize, last: bool| -> Option<()> {
        if last {
            let count = starts.len() - row;
            if count == 1 && starts.last().copied()? as usize == end {
                return None;
            }
            if width == 0 {
                width = count;
            } else if width != count {
                return None;
            }
            row = starts.len();
        }
        starts.push((end + 1) as u32);
        Some(())
    };
    let (blocks, tail) = bytes.as_chunks::<64>();
    for (i, block) in blocks.iter().enumerate() {
        if i == 64 {
            let estimate = (starts.len() - 1).saturating_mul(blocks.len() / i);
            starts.reserve(estimate.saturating_add(estimate / 16).min(1 << 20));
        }
        let mut hits = delimiters(block, sep)?;
        while hits != 0 {
            let at = hits.trailing_zeros() as usize;
            emit(&mut starts, i * 64 + at, block[at] == b'\n')?;
            hits &= hits - 1;
        }
    }
    let mut hits = scalar(tail, sep)?;
    while hits != 0 {
        let at = hits.trailing_zeros() as usize;
        emit(&mut starts, blocks.len() * 64 + at, tail[at] == b'\n')?;
        hits &= hits - 1;
    }
    if !text.ends_with('\n') {
        emit(&mut starts, bytes.len(), true)?;
    }
    if starts.capacity() / 2 > starts.len() {
        starts.shrink_to_fit();
    }
    Some(Rectangle {
        width,
        cells: FieldRanges::Delimited(starts),
    })
}

#[cfg(target_arch = "x86_64")]
#[inline]
fn delimiters(block: &[u8; 64], sep: u8) -> Option<u64> {
    use std::arch::x86_64::*;
    // SAFETY: SSE2 is part of x86-64. Each load reads exactly one
    // initialized 16-byte chunk. Signed comparison also flags all
    // non-ASCII bytes. Only LF and the separator may be whitespace.
    unsafe {
        let mut reject = _mm_setzero_si128();
        let mut hits = 0;
        for (i, part) in block.as_chunks::<16>().0.iter().enumerate() {
            let data = _mm_loadu_si128(part.as_ptr().cast());
            let fields = _mm_cmpeq_epi8(data, _mm_set1_epi8(sep as i8));
            let lines = _mm_cmpeq_epi8(data, _mm_set1_epi8(b'\n' as i8));
            let split = _mm_or_si128(fields, lines);
            let low = _mm_cmplt_epi8(data, _mm_set1_epi8(b'!' as i8));
            let quote = _mm_cmpeq_epi8(data, _mm_set1_epi8(b'"' as i8));
            reject = _mm_or_si128(reject, _mm_or_si128(quote, _mm_andnot_si128(split, low)));
            hits |= (_mm_movemask_epi8(split) as u64) << (i * 16);
        }
        (_mm_movemask_epi8(reject) == 0).then_some(hits)
    }
}

fn scalar(block: &[u8], sep: u8) -> Option<u64> {
    let mut hits = 0;
    for (i, &byte) in block.iter().enumerate() {
        if byte == sep || byte == b'\n' {
            hits |= 1u64 << i;
        } else if !byte.is_ascii() || byte <= b' ' || byte == b'"' {
            return None;
        }
    }
    Some(hits)
}

#[cfg(not(target_arch = "x86_64"))]
use scalar as delimiters;

#[cfg(test)]
mod tests {
    use super::super::{general, rectangle};
    use super::*;

    #[test]
    fn every_byte_lane_validates_separators_quotes_and_high_bytes() {
        for sep in [b',', b' ', b'\t', b'\0', 127] {
            for i in 0..64 {
                let mut block = [b'x'; 64];
                block[(i + 3) % 64] = sep;
                block[(i + 7) % 64] = b'\n';
                for b in 0..=255 {
                    block[i] = b;
                    assert_eq!(
                        delimiters(&block, sep),
                        scalar(&block, sep),
                        "{sep} {i} {b}"
                    );
                }
            }
        }
    }

    #[test]
    fn shared_boundaries_keep_empty_fields_and_virtual_end() {
        for sep in [",", "\t", " ", "\0"] {
            for n in 0..64 {
                let s = format!(
                    "{}x{sep}a{sep}\n{sep}{sep}b\nc{sep}{sep}{}",
                    "p".repeat(4096 + n),
                    if n % 2 == 0 { "" } else { "\n" }
                );
                let got = rectangle(&s, sep).unwrap();
                let reference = general(&s, sep).unwrap();
                assert!(matches!(got.cells, FieldRanges::Delimited(_)));
                assert_eq!((got.width, got.cells.len()), (3, 9));
                for i in 0..9 {
                    let field = |r: &Rectangle| &s[r.cells.get(i).unwrap()];
                    assert_eq!(field(&got), field(&reference));
                }
                assert!(got.cells.get(9).is_none());
            }
        }
    }

    #[test]
    fn late_misses_keep_the_normal_reader_in_charge() {
        for suffix in [
            "k,v\n\nx,y",
            "x,y,z",
            "\na,b",
            "a,b\r\n",
            "x,\u{3000}y",
            "a,\"x\"",
            "x,b ",
        ] {
            let s = format!("{}{suffix}", "a,b\n".repeat(1025));
            assert!(read(&s, b',').is_none());
            let strings = |r: Rectangle| {
                (
                    r.width,
                    (0..r.cells.len())
                        .map(|i| &s[r.cells.get(i).unwrap()])
                        .collect::<Vec<_>>(),
                )
            };
            let expected = if s.contains('"') {
                None
            } else {
                general(&s, ",").map(strings)
            };
            assert_eq!(rectangle(&s, ",").map(strings), expected);
        }
    }
}
