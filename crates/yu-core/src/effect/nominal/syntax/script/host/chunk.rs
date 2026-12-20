//! §8.5. No open file or mutable cursor crosses a user continuation.
//! A new request always supplies its own absolute byte offset.
use num_bigint::BigInt;
use std::fs::File;
use std::io::{self, ErrorKind, Read, Seek, SeekFrom};
use std::path::PathBuf;
use std::sync::Arc;

pub(super) fn read(path: PathBuf, start: &BigInt, size: &BigInt) -> io::Result<Arc<str>> {
    if start.sign() == num_bigint::Sign::Minus || size.sign() != num_bigint::Sign::Plus {
        return Err(io::Error::other(
            "expected a nonnegative byte position and a positive chunk size",
        ));
    }
    // Size is a hint. A large, arbitrary-precision argument must not
    // turn into an unbounded allocation.
    const MAX: usize = 1024 * 1024;
    let size = usize::try_from(size).unwrap_or(MAX).min(MAX);
    let mut file = File::open(path)?;
    let Ok(start) = u64::try_from(start) else {
        return Ok("".into());
    };
    if start > 0 {
        if start >= file.metadata()?.len() {
            return Ok("".into());
        }
        file.seek(SeekFrom::Start(start))?;
    }
    prefix(&mut file, size).map(Into::into)
}

// A valid prefix is observable before any later bad row. Any bytes
// beyond that prefix are read again from the next explicit position.
fn prefix(reader: &mut impl Read, size: usize) -> io::Result<String> {
    let mut bytes = vec![0; size];
    let n = loop {
        match reader.read(&mut bytes) {
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            result => break result?,
        }
    };
    bytes.truncate(n);
    loop {
        match String::from_utf8(bytes) {
            Ok(text) => return Ok(text),
            Err(err) => {
                let bad = err.utf8_error();
                bytes = err.into_bytes();
                if bad.valid_up_to() != 0 {
                    bytes.truncate(bad.valid_up_to());
                } else if bad.error_len().is_some() {
                    return Err(io::Error::other(bad));
                } else {
                    // A short read or small hint split the first scalar.
                    // Only that scalar may grow past the requested size.
                    let mut one = [0];
                    reader.read_exact(&mut one)?;
                    bytes.push(one[0]);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_small_hints_preserve_unicode_and_make_progress() {
        for text in ["", "\r\n", "a🍎e\u{301}\nβ\r\n終", "🍎🍎🍎", "\n\n"] {
            for hint in 1..=text.len() + 1 {
                let mut rest = text;
                while !rest.is_empty() {
                    let part = prefix(&mut rest.as_bytes(), hint).unwrap();
                    assert!(!part.is_empty());
                    assert!(part.len() <= hint || part.chars().count() == 1);
                    rest = rest.strip_prefix(&part).unwrap();
                }
                assert!(prefix(&mut rest.as_bytes(), hint).unwrap().is_empty());
            }
        }
    }

    #[test]
    fn a_short_read_can_split_even_the_first_scalar() {
        let mut stream = b"\xf0".as_slice().chain(b"\x9f\x8d\x8e!".as_slice());
        assert_eq!(prefix(&mut stream, 10).unwrap(), "🍎");
        assert_eq!(prefix(&mut stream, 10).unwrap(), "!");
    }
}
