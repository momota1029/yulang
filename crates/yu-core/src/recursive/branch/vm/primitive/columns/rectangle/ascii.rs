//! FieldBoundary. In ASCII only CR LF forms a joined pair. Neither
//! byte can be the separator, and trimming the last field removes
//! both. A blank row is skipped only if it contains no separator.
use super::{FieldRanges, Rectangle};
use std::ops::Range;

pub(super) fn read(text: &str, sep: u8) -> Option<Rectangle> {
    let bytes = text.as_bytes();
    let mut scan = Scan::default();
    let (blocks, rest) = bytes.as_chunks::<16>();
    for (i, block) in blocks.iter().enumerate() {
        // Estimate from emitted fields, excluding skipped lines.
        // Cap the extra space if later fields are much larger.
        if i == 256 {
            let estimate = scan.cells.len().saturating_mul(blocks.len() / i);
            let extra = estimate.saturating_add(estimate / 16).min(1 << 20);
            scan.cells.reserve(extra);
        }
        let mut hits = delimiters(block, sep);
        while hits != 0 {
            let at = hits.trailing_zeros() as usize;
            scan.emit(text, i * 16 + at, block[at] == b'\n')?;
            hits &= hits - 1;
        }
    }
    for (j, &byte) in rest.iter().enumerate() {
        if byte == sep || byte == b'\n' {
            scan.emit(text, blocks.len() * 16 + j, byte == b'\n')?;
        }
    }
    if !text.ends_with('\n') {
        scan.emit(text, bytes.len(), true)?;
    }
    let Scan {
        mut cells, width, ..
    } = scan;
    if cells.capacity() / 2 > cells.len() {
        cells.shrink_to_fit();
    }
    (width > 0).then_some(Rectangle {
        width,
        cells: FieldRanges::Compact(cells),
    })
}

#[derive(Default)]
struct Scan {
    cells: Vec<Range<u32>>,
    width: usize,
    start: usize,
    row: usize,
}

impl Scan {
    #[inline(always)]
    fn emit(&mut self, text: &str, end: usize, last: bool) -> Option<()> {
        let bytes = text.as_bytes();
        let (mut a, mut b) = (self.start, end);
        if a < b && (bytes[a] <= b' ' || bytes[b - 1] <= b' ') {
            let trimmed = text[a..b].trim();
            a = if trimmed.is_empty() {
                b
            } else {
                trimmed.as_ptr().addr() - bytes.as_ptr().addr()
            };
            b = a + trimmed.len();
        }
        self.start = end.saturating_add(1);
        if last && self.row == self.cells.len() && a == b {
            return Some(());
        }
        self.cells.push(a as u32..b as u32);
        if last {
            let count = self.cells.len() - self.row;
            if self.width == 0 {
                self.width = count;
            } else if self.width != count {
                return None;
            }
            self.row = self.cells.len();
        }
        Some(())
    }
}

#[cfg(target_arch = "x86_64")]
#[inline]
fn delimiters(block: &[u8; 16], sep: u8) -> u16 {
    use std::arch::x86_64::*;
    // SAFETY: SSE2 is part of x86-64. The unaligned load reads
    // exactly the 16 initialized bytes in this array.
    unsafe {
        let data = _mm_loadu_si128(block.as_ptr().cast());
        let fields = _mm_cmpeq_epi8(data, _mm_set1_epi8(sep as i8));
        let lines = _mm_cmpeq_epi8(data, _mm_set1_epi8(b'\n' as i8));
        _mm_movemask_epi8(_mm_or_si128(fields, lines)) as u16
    }
}

#[cfg(any(test, not(target_arch = "x86_64")))]
#[cfg_attr(not(target_arch = "x86_64"), inline)]
fn scalar(block: &[u8; 16], sep: u8) -> u16 {
    let mut hits = 0;
    for (i, &b) in block.iter().enumerate() {
        hits |= u16::from(b == sep || b == b'\n') << i;
    }
    hits
}

#[cfg(not(target_arch = "x86_64"))]
use scalar as delimiters;

#[cfg(test)]
mod tests {
    use super::super::general;
    use super::*;

    #[test]
    fn blank_prefix_does_not_reserve_a_field_for_each_newline() {
        let source = format!("{}a,b\n{},y", "\n".repeat(4096), "x".repeat(1 << 20));
        let FieldRanges::Compact(cells) = read(&source, b',').unwrap().cells else {
            panic!()
        };
        assert_eq!(cells.len(), 4);
        assert!(cells.capacity() <= 8);
    }

    #[test]
    fn byte_lanes_include_every_delimiter_and_only_delimiters() {
        for sep in 0..=127 {
            for offset in 0..16 {
                let mut block = [b'z'; 16];
                block[offset] = sep;
                block[(offset + 1) % 16] = b'\n';
                block[(offset + 3) % 16] = sep;
                assert_eq!(delimiters(&block, sep), scalar(&block, sep));
            }
        }
    }

    #[test]
    fn row_boundaries_match_general_split_across_blocks_and_tails() {
        for sep in [",", " ", "\t", "\x0b", "\0", "|"] {
            let check = |source: &str| {
                let strings = |t: Rectangle| {
                    (
                        t.width,
                        (0..t.cells.len())
                            .map(|i| &source[t.cells.get(i).unwrap()])
                            .collect::<Vec<_>>(),
                    )
                };
                assert_eq!(
                    read(source, sep.as_bytes()[0]).map(strings),
                    general(source, sep).map(strings),
                    "{source:?}"
                );
            };
            for n in 0..48 {
                let pad = "X".repeat(n);
                for end in ["", "\n", "\r\n"] {
                    check(&format!("{pad}k{sep}v\n \r\n{sep}\r\nx{sep}y{end}"));
                    check(&format!("k{sep}v\n{pad}x{sep}y{sep}z{end}"));
                    check(&format!("\n{pad}{sep}\x0b0\x0b\n{sep}{end}"));
                    check(&format!("{pad}\x0b\n\r\n\t\x0c{end}"));
                }
            }
            check(&format!("a{sep}b\n").repeat(2048));
        }
    }
}
