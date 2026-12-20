//! §8.5. Per-execution tables live outside continuation snapshots.
//! Only complete blocks go to disk. A read can be followed by more
//! appends, so neither operation assumes a particular file position.
use super::{BigInt, RunError};
use crate::recursive::branch::handlers::{RowReply, RowRequest};
use std::{
    collections::HashMap,
    fs::File,
    io::{self, Read, Seek, SeekFrom, Write},
};

#[derive(Default)]
pub(super) struct Tables {
    last: usize,
    open: HashMap<usize, Table>,
}

impl Tables {
    pub(super) fn serve(&mut self, request: RowRequest<'_>) -> Result<RowReply, RunError> {
        let key = |n: &BigInt| usize::try_from(n).map_err(|_| invalid("invalid table ID"));
        match request {
            RowRequest::Create => {
                self.last = self
                    .last
                    .checked_add(1)
                    .ok_or_else(|| invalid("no more table IDs"))?;
                self.open.insert(self.last, Table::default());
                Ok(RowReply::Id(self.last.into()))
            }
            RowRequest::Close(id) => {
                self.open
                    .remove(&key(id)?)
                    .ok_or_else(|| invalid("invalid table ID"))?;
                Ok(RowReply::Unit)
            }
            RowRequest::Push(id, values) => {
                self.table(key(id)?)?.push(values)?;
                Ok(RowReply::Unit)
            }
            RowRequest::Get(id, index) => {
                let table = self.table(key(id)?)?;
                let i = usize::try_from(index).map_err(|_| invalid("row index out of range"))?;
                table.get(i).map(RowReply::Row)
            }
        }
    }

    fn table(&mut self, id: usize) -> Result<&mut Table, RunError> {
        self.open
            .get_mut(&id)
            .ok_or_else(|| invalid("invalid table ID"))
    }
}

fn invalid(reason: &str) -> RunError {
    RunError::Abort(format!("std::io::float_rows: {reason}").into())
}

fn failed(e: io::Error) -> RunError {
    invalid(&format!("temporary file operation failed ({e})"))
}

// TrainingBlocks.rows: file prefix ++ tail. Fixed width makes every
// block addressable without keeping an index proportional to row count.
#[derive(Default)]
struct Table {
    count: usize,
    stride: usize,
    block: usize,
    tail: Vec<u8>,
    file: Option<File>,
    loaded: Option<usize>,
    cache: Vec<u8>,
}

const BLOCK_BYTES: usize = 64 * 1024;

impl Table {
    fn push(&mut self, values: &[f64]) -> Result<(), RunError> {
        let bytes = std::mem::size_of_val(values);
        if bytes == 0 {
            return Err(invalid("empty row"));
        }
        if self.count == 0 {
            self.stride = bytes;
            self.block = (BLOCK_BYTES / bytes).max(1) * bytes;
        } else if bytes != self.stride {
            return Err(invalid("row width mismatch"));
        }
        let next = self
            .count
            .checked_add(1)
            .ok_or_else(|| invalid("too many rows"))?;
        self.tail.reserve(bytes);
        for x in values {
            self.tail.extend_from_slice(&x.to_ne_bytes());
        }
        if self.tail.len() == self.block {
            let file = match &mut self.file {
                None => self.file.insert(tempfile::tempfile().map_err(failed)?),
                Some(file) => {
                    file.seek(SeekFrom::End(0)).map_err(failed)?;
                    file
                }
            };
            file.write_all(&self.tail).map_err(failed)?;
            self.tail.clear();
        }
        self.count = next;
        Ok(())
    }

    fn get(&mut self, index: usize) -> Result<Vec<f64>, RunError> {
        if index >= self.count {
            return Err(invalid("row index out of range"));
        }
        let per_block = self.block / self.stride;
        let number = index / per_block;
        let offset = index % per_block * self.stride;
        let source = if number == self.count / per_block {
            &self.tail
        } else {
            if self.loaded != Some(number) {
                let file = self.file.as_mut().ok_or(RunError::InvalidImage)?;
                let pos = (number as u64)
                    .checked_mul(self.block as u64)
                    .ok_or_else(|| invalid("file offset out of range"))?;
                self.cache.resize(self.block, 0);
                file.seek(SeekFrom::Start(pos)).map_err(failed)?;
                file.read_exact(&mut self.cache).map_err(failed)?;
                self.loaded = Some(number);
            }
            &self.cache
        };
        Ok(source[offset..offset + self.stride]
            .chunks_exact(8)
            .map(|bytes| f64::from_ne_bytes(bytes.try_into().unwrap()))
            .collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn both_sides_of_each_block_survive_seeks_and_later_appends() {
        let mut table = Table::default();
        let width = 3;
        let limit = BLOCK_BYTES / (8 * width);
        let row = |i: usize| {
            [
                i as f64,
                -0.0,
                f64::from_bits(0x7ff8_0000_0000_0000 | i as u64),
            ]
        };
        for i in 0..(3 * limit + 1) {
            table.push(&row(i)).unwrap();
            if i + 1 == limit - 1 {
                assert!(table.file.is_none());
            }
            if i + 1 == limit {
                assert!(table.file.is_some());
            }
            if i == limit * 2 {
                table.get(0).unwrap(); // leave the file position in the middle
            }
        }
        let size = || table.file.as_ref().unwrap().metadata().unwrap().len();
        assert_eq!(size(), (3 * limit * 8 * width) as u64);
        assert_eq!(table.tail.len(), 8 * width);
        for i in [
            0,
            limit,
            3 * limit,
            limit - 1,
            2 * limit - 1,
            2 * limit,
            1,
            3 * limit - 1,
        ] {
            let actual = table.get(i).unwrap();
            assert_eq!(actual.len(), width);
            assert!(
                actual
                    .iter()
                    .zip(row(i))
                    .all(|(a, b)| a.to_bits() == b.to_bits())
            );
        }
        assert!(table.cache.len() <= BLOCK_BYTES);
    }

    #[test]
    fn wide_rows_have_their_own_blocks_and_short_reads_abort() {
        let mut table = Table::default();
        let row = vec![f64::INFINITY; BLOCK_BYTES / 8 + 1];
        table.push(&row).unwrap();
        table.push(&row).unwrap();
        assert_eq!(table.get(1).unwrap(), row);
        table.file.as_mut().unwrap().set_len(0).unwrap();
        assert!(matches!(table.get(0), Err(RunError::Abort(e)) if e.contains("temporary file")));
    }
}
