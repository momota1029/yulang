//! Convert the canonical column order emitted by print_mtx directly
//! into CSC vectors, including empty columns and split column runs.
use std::io::BufRead;

use anyhow::{Context, Result, ensure};
use hdf5::{Dataset, File, H5Type};

use super::HEADER;
use crate::{Matrix, numbers::number};

fn natural(s: &str) -> Result<usize> {
    let reason = "expected a nonnegative integer below 2^63";
    ensure!(s.bytes().all(|b| b.is_ascii_digit()), reason);
    let n: usize = s.parse().context(reason)?;
    ensure!(i64::try_from(n).is_ok(), reason);
    Ok(n)
}

struct Buffer<T> {
    target: Dataset,
    block: usize,
    written: usize,
    pending: Vec<T>,
}

impl<T: H5Type> Buffer<T> {
    fn new(target: Dataset, block: usize) -> Self {
        Self {
            target,
            block,
            written: 0,
            pending: Vec::new(),
        }
    }

    fn push(&mut self, value: T) -> Result<()> {
        self.pending.push(value);
        if self.pending.len() == self.block {
            self.flush()?;
        }
        Ok(())
    }

    fn flush(&mut self) -> Result<()> {
        if !self.pending.is_empty() {
            let end = self.written + self.pending.len();
            self.target
                .write_slice(self.pending.as_slice(), self.written..end)?;
            self.written = end;
            self.pending.clear();
        }
        Ok(())
    }
}

pub fn ingest(input: &mut dyn BufRead, file: &File, args: &Matrix) -> Result<()> {
    let mut lines = input.lines();
    let header = lines.next().transpose()?.unwrap_or_default();
    let header = header
        .trim_start_matches('\u{feff}')
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ");
    ensure!(
        header.eq_ignore_ascii_case(HEADER),
        "expected Matrix Market coordinate real general"
    );
    let mut records = lines.filter(|s| {
        !s.as_ref().is_ok_and(|s| {
            let s = s.trim();
            s.is_empty() || s.starts_with('%')
        })
    });
    let dims = records
        .next()
        .transpose()?
        .context("missing Matrix Market dimensions")?;
    let dims: Vec<_> = dims.split_whitespace().collect();
    ensure!(dims.len() == 3, "invalid Matrix Market dimensions");
    let (n, p, count) = (natural(dims[0])?, natural(dims[1])?, natural(dims[2])?);
    ensure!(
        count <= n.saturating_mul(p),
        "too many records for canonical CSC"
    );
    let block = args.block_entries.get();
    let group = if args.group == "/" {
        file.group("/")?
    } else {
        file.create_group(&args.group)?
    };
    group
        .new_dataset_builder()
        .with_data(&[n as i64, p as i64])
        .create("shape")?;
    // The fill value covers the last endpoint and all trailing empty
    // columns without allocating an in-memory pointer vector.
    let length = p.checked_add(1).context("too many columns")?;
    let ptr = group
        .new_dataset::<i64>()
        .shape([length])
        .chunk([length.min(4096)])
        .fill_value(count as i64)
        .create("indptr")?;
    let mut offsets = Buffer::new(ptr, block);
    let mut rows = Buffer::new(
        group
            .new_dataset::<i64>()
            .shape([count])
            .create("indices")?,
        block,
    );
    let mut data = Buffer::new(
        group.new_dataset::<f64>().shape([count]).create("data")?,
        block,
    );
    let mut previous = None;
    let mut seen = 0;
    let mut next_col = 0;
    for line in records {
        let line = line?;
        let fields: Vec<_> = line.split_whitespace().collect();
        ensure!(
            fields.len() == 3 && seen < count,
            "unexpected Matrix Market record"
        );
        let (i, j) = (natural(fields[0])?, natural(fields[1])?);
        ensure!(
            (1..=n).contains(&i) && (1..=p).contains(&j),
            "Matrix Market coordinate out of bounds"
        );
        let x = number(fields[2])?;
        ensure!(
            x != 0.0 && previous.is_none_or(|pair| pair < (j, i)),
            "expected strictly column-ordered nonzeros, use read_mtx and print_mtx first"
        );
        while next_col < j {
            offsets.push(seen as i64)?;
            next_col += 1;
        }
        rows.push((i - 1) as i64)?;
        data.push(x)?;
        seen += 1;
        previous = Some((j, i));
    }
    ensure!(seen == count, "missing Matrix Market records");
    offsets.flush()?;
    rows.flush()?;
    data.flush()
}
