//! Whole-file requests return immutable UTF-8. For a bounded, accurate
//! length hint, read directly into the allocation shared by the VM.
use std::fs::File;
use std::io::{self, ErrorKind, Read};
use std::path::PathBuf;
use std::sync::Arc;

pub(super) fn read(path: PathBuf) -> io::Result<Arc<str>> {
    let file = File::open(path)?;
    let hint = file
        .metadata()
        .ok()
        .filter(|m| m.is_file())
        .map_or(0, |m| m.len());
    if !(64 * 1024..=16 * 1024 * 1024).contains(&hint) {
        return io::read_to_string(file).map(Into::into);
    }
    read_sized(file, hint as usize)
}

fn read_sized(mut reader: impl Read, hint: usize) -> io::Result<Arc<str>> {
    // SAFETY: zero is a valid initialized u8. Read may inspect the entire
    // destination, including any bytes it will leave untouched.
    let mut data = unsafe { Arc::<[u8]>::new_zeroed_slice(hint).assume_init() };
    let bytes = Arc::get_mut(&mut data).unwrap();
    let mut filled = 0;
    while filled < hint {
        let n = retry(&mut reader, &mut bytes[filled..])?;
        if n == 0 {
            break;
        }
        filled += n;
    }
    let mut probe = [0; 32];
    let mut extra = 0;
    if filled == hint {
        extra = retry(&mut reader, &mut probe)?;
        if extra == 0 && valid_utf8(bytes) {
            // SAFETY: the entire allocation is valid UTF-8 and the mutable
            // borrow has ended. [u8] and str have the same layout and byte
            // length metadata. Rebuild the sole Arc from its raw pointer once.
            return Ok(unsafe { Arc::from_raw(Arc::into_raw(data) as *const str) });
        }
    }

    // Decode a single byte stream, even if a scalar straddles the hint.
    // Stop at the first EOF and let read_to_string report invalid UTF-8.
    let text = if extra == 0 {
        io::read_to_string(&bytes[..filled])?
    } else {
        io::read_to_string((&bytes[..filled]).chain(&probe[..extra]).chain(reader))?
    };
    drop(data);
    Ok(text.into())
}

fn valid_utf8(mut bytes: &[u8]) -> bool {
    // ASCII ends on a scalar boundary. Skip whole blocks so a late
    // non-ASCII byte only makes us recheck the current block.
    while let Some((block, rest)) = bytes.split_first_chunk::<4096>() {
        if !block.is_ascii() {
            break;
        }
        bytes = rest;
    }
    str::from_utf8(bytes).is_ok()
}

fn retry(reader: &mut impl Read, buf: &mut [u8]) -> io::Result<usize> {
    loop {
        match reader.read(buf) {
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            result => return result,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_short_and_growing_files_keep_complete_scalars() {
        let text = format!("{}🍎{}", "a".repeat(65535), "犬".repeat(24));
        for hint in [65536, 65537, text.len(), text.len() + 1] {
            assert_eq!(&*read_sized(text.as_bytes(), hint).unwrap(), text);
        }
        assert_eq!(&*read_sized(io::empty(), 65536).unwrap(), "");
    }

    #[test]
    fn ascii_blocks_preserve_utf8_validation_at_boundaries_and_in_the_tail() {
        let mut bytes = vec![b'a'; 65536 + 4096 + 3];
        assert!(valid_utf8(&bytes));
        for i in [65535, 65536, 65537, bytes.len() - 1] {
            bytes[i] = 0x80;
            assert!(!valid_utf8(&bytes));
            bytes[i] = b'a';
        }
    }

    #[test]
    fn invalid_bytes_keep_the_standard_error_at_any_boundary() {
        let input = b"x\xf0\x9f\x8d\xff";
        let expected = io::read_to_string(input.as_slice()).unwrap_err();
        for hint in 1..=input.len() + 1 {
            let err = read_sized(input.as_slice(), hint).unwrap_err();
            assert_eq!(err.kind(), expected.kind());
            assert_eq!(err.to_string(), expected.to_string());
        }
    }

    #[test]
    fn interruptions_and_short_reads_include_the_eof_probe() {
        struct Slow<'a>(&'a [u8], bool);
        impl Read for Slow<'_> {
            fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
                self.1 = !self.1;
                if self.1 {
                    return Err(ErrorKind::Interrupted.into());
                }
                let n = buf.len().min(1);
                self.0.read(&mut buf[..n])
            }
        }
        let text = "🍎β";
        for hint in [1, text.len()] {
            assert_eq!(
                &*read_sized(Slow(text.as_bytes(), false), hint).unwrap(),
                text
            );
        }
    }

    #[test]
    fn a_read_error_takes_precedence_over_invalid_bytes() {
        struct Failed;
        impl Read for Failed {
            fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
                Err(io::Error::other("failed read"))
            }
        }
        for hint in 1..=3 {
            let input = b"\xffa".as_slice().chain(Failed);
            let err = read_sized(input, hint).unwrap_err();
            assert_eq!(err.to_string(), "failed read");
        }
    }
}
