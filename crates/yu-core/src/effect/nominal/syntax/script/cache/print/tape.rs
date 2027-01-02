//! Compress only the executable part of a print record. Manifest and
//! edit checks run before decompression. The authenticated slot and its
//! size limit are shared with other records and remain unchanged.
use super::Buffer;
use flate2::{Compression, write::ZlibEncoder};
use std::io::{self, BufWriter, Write};
use zlib_rs::{Inflate, InflateFlush, Status};

// Bound work even for extremely compressible programs. The writer
// enforces the same bound as the reader, without building a second tape.
const MAX_RAW: usize = 4 * super::super::LIMIT;

pub(super) fn encode(
    out: &mut Buffer,
    save: impl FnOnce(&mut dyn Write) -> Option<()>,
) -> Option<()> {
    let start = out.0.len();
    out.write_all(&[0; 4]).ok()?;
    let mut writer = BufWriter::new(Tape {
        encoder: ZlibEncoder::new(out, Compression::new(3)),
        size: 0,
    });
    save(&mut writer)?;
    let Tape { encoder, size } = writer.into_inner().ok()?;
    let out = encoder.finish().ok()?;
    out.0[start..start + 4].copy_from_slice(&u32::try_from(size).ok()?.to_le_bytes());
    Some(())
}

pub(super) fn decode(bytes: &[u8]) -> Option<Vec<u8>> {
    let (size, compressed) = bytes.split_first_chunk::<4>()?;
    let size = u32::from_le_bytes(*size) as usize;
    if size > MAX_RAW {
        return None;
    }
    // Leave room to detect excess output and consume the zlib trailer.
    let mut result = vec![0; size + 1];
    let mut decoder = Inflate::new(true, 15);
    let status = decoder
        .decompress(compressed, &mut result, InflateFlush::Finish)
        .ok()?;
    if status != Status::StreamEnd
        || decoder.total_in() != compressed.len() as u64
        || decoder.total_out() != size as u64
    {
        return None;
    }
    result.truncate(size);
    Some(result)
}

struct Tape<'a> {
    encoder: ZlibEncoder<&'a mut Buffer>,
    size: usize,
}

impl Write for Tape<'_> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if bytes.len() > MAX_RAW - self.size {
            return Err(io::ErrorKind::FileTooLarge.into());
        }
        let written = self.encoder.write(bytes)?;
        self.size += written;
        Ok(written)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.encoder.flush()
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::LIMIT;
    use super::*;

    #[test]
    fn full_tape_round_trips_within_the_original_disk_limit() {
        let mut out = Buffer(vec![42]);
        let raw = vec![7; MAX_RAW];
        encode(&mut out, |w| w.write_all(&raw).ok()).unwrap();
        assert_eq!(out.0[0], 42);
        assert!(out.0.len() <= LIMIT);
        assert_eq!(decode(&out.0[1..]).unwrap(), raw);
        assert!(
            encode(&mut Buffer(vec![]), |w| {
                w.write_all(&raw).ok()?;
                w.write_all(&[0]).ok()
            })
            .is_none()
        );
        assert!(
            encode(&mut Buffer(vec![0; LIMIT - 4]), |w| w
                .write_all(&raw[..128])
                .ok())
            .is_none()
        );
    }

    #[test]
    fn a_single_complete_stream_is_required_even_for_an_empty_program() {
        for bytes in [&b""[..], b"paper"] {
            let mut out = Buffer(vec![]);
            encode(&mut out, |w| w.write_all(bytes).ok()).unwrap();
            let mut data = out.0;
            assert_eq!(decode(&data).unwrap(), bytes);
            *data.last_mut().unwrap() ^= 1; // Adler-32
            assert!(decode(&data).is_none());
            *data.last_mut().unwrap() ^= 1;
            data.extend_from_within(4..);
            assert!(decode(&data).is_none());
        }
    }

    #[test]
    fn sizes_truncation_and_trailing_bytes_are_checked() {
        let mut out = Buffer(vec![]);
        encode(&mut out, |w| w.write_all(b"paper").ok()).unwrap();
        let mut data = out.0;
        for end in 0..data.len() {
            assert!(decode(&data[..end]).is_none());
        }
        data.push(0);
        assert!(decode(&data).is_none());
        data.pop();
        for n in [4, 6, MAX_RAW as u32 + 1, u32::MAX] {
            data[..4].copy_from_slice(&n.to_le_bytes());
            assert!(decode(&data).is_none());
        }
    }
}
