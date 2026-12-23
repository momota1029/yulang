//! The csv reader accepts a truncated quoted field and drops empty
//! lines. Either could silently change a matrix. Check record boundaries
//! on the same byte stream without keeping a second copy of each row.
use std::io::{self, Cursor, ErrorKind, Read};

#[derive(Clone, Copy, PartialEq)]
enum State {
    Start,
    Field,
    Plain,
    Quoted,
    Closing,
}

struct Checked<R> {
    source: R,
    delimiter: u8,
    state: State,
    cr: bool,
}

pub fn checked(mut input: impl Read, delimiter: u8) -> io::Result<impl Read> {
    let mut prefix = Vec::new();
    input.by_ref().take(3).read_to_end(&mut prefix)?;
    if prefix == b"\xef\xbb\xbf" {
        prefix.clear();
    }
    Ok(Checked {
        source: Cursor::new(prefix).chain(input),
        delimiter,
        state: State::Start,
        cr: false,
    })
}

impl<R: Read> Read for Checked<R> {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        use State::*;
        let n = self.source.read(out)?;
        if n == 0 && !out.is_empty() && self.state == Quoted {
            return Err(io::Error::new(
                ErrorKind::InvalidData,
                "unexpected end of data in quoted field",
            ));
        }
        for &b in &out[..n] {
            if std::mem::take(&mut self.cr) && b == b'\n' {
                continue;
            }
            self.state = match (self.state, b) {
                (Quoted, b'"') => Closing,
                (Quoted, _) => Quoted,
                (Start | Field | Closing, b'"') => Quoted,
                (Start, b'\r' | b'\n') => {
                    return Err(io::Error::new(ErrorKind::InvalidData, "empty record"));
                }
                (_, b'\r' | b'\n') => {
                    self.cr = b == b'\r';
                    Start
                }
                (_, x) if x == self.delimiter => Field,
                (Closing, _) => {
                    return Err(io::Error::new(
                        ErrorKind::InvalidData,
                        "unexpected byte after closing quote",
                    ));
                }
                _ => Plain,
            };
        }
        Ok(n)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn boundaries_are_independent_of_read_sizes() {
        for (text, valid) in [
            ("\u{feff}\"key\",\"x\"\r\n\"r\r\n\"\"s\",1\r\n", true),
            (",x\r\"a\n\nb\",1", true),
            (",x\nr,\"2", false),
            (",x\nr,\"2\"z", false),
            (",x\n\nr,2", false),
        ] {
            for width in 1..=text.len() {
                let mut input = checked(text.as_bytes(), b',').unwrap();
                let mut buf = vec![0; width];
                let mut got = Vec::new();
                loop {
                    match input.read(&mut buf) {
                        Ok(0) => {
                            assert!(valid, "{text:?}");
                            assert_eq!(got, text.trim_start_matches('\u{feff}').as_bytes());
                            break;
                        }
                        Ok(n) => got.extend_from_slice(&buf[..n]),
                        Err(e) => {
                            assert!(!valid && e.kind() == ErrorKind::InvalidData);
                            break;
                        }
                    }
                }
            }
        }
    }
}
