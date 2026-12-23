//! One handle namespace per execution, outside continuation snapshots.
//! A successful save consumes the table. Other handles drop on return
//! or abort, and dropping the last staging handle removes its file.
use super::{BigInt, HashMap, RunError, Value, native_path};
use crate::recursive::branch::handlers::{Hdf5Reply as Reply, Hdf5Request as Request};
use yu_hdf5_matrix::{Block, Table};

#[derive(Default)]
pub(super) struct Tables {
    last: usize,
    open: HashMap<usize, Table>,
}

impl Tables {
    pub(super) fn serve(&mut self, request: Request<'_>) -> Result<Reply, RunError> {
        match request {
            Request::Open(path, dataset, order) => {
                let path = native_path(path).map_err(invalid)?;
                self.register(Table::open(&path, dataset, order).map_err(invalid)?)
            }
            Request::Create(path, dataset, order, rows, cols) => {
                let path = native_path(path).map_err(invalid)?;
                self.register(
                    Table::create(&path, dataset, order, &names(rows)?, &names(cols)?)
                        .map_err(invalid)?,
                )
            }
            Request::Extent(id, axis) => Ok(Reply::Number(self.lookup(id)?.shape()[axis])),
            Request::Labels(id, axis, [a, b]) => self
                .lookup(id)?
                .ids(axis, index(a)?..index(b)?)
                .map(Reply::Names)
                .map_err(invalid),
            Request::Read(id, [a, b, c, d]) => {
                let block = self
                    .lookup(id)?
                    .read(index(a)?..index(b)?, index(c)?..index(d)?)
                    .map_err(invalid)?;
                Ok(Reply::Block(block.values, block.na, block.nan))
            }
            Request::Write(id, [a, b, c, d], values, na, nan) => {
                self.lookup(id)?
                    .write(
                        index(a)?..index(b)?,
                        index(c)?..index(d)?,
                        Block {
                            values: values.to_vec(),
                            na: indices(na)?,
                            nan: indices(nan)?,
                        },
                    )
                    .map_err(invalid)?;
                Ok(Reply::Unit)
            }
            Request::Save(id) | Request::Close(id) => {
                let table = self
                    .open
                    .remove(&index(id)?)
                    .ok_or_else(|| invalid("invalid table ID"))?;
                if matches!(request, Request::Save(_)) {
                    table.save().map_err(invalid)?;
                }
                Ok(Reply::Unit)
            }
        }
    }

    fn register(&mut self, table: Table) -> Result<Reply, RunError> {
        self.last = self
            .last
            .checked_add(1)
            .ok_or_else(|| invalid("no more table IDs"))?;
        self.open.insert(self.last, table);
        Ok(Reply::Number(self.last))
    }

    fn lookup(&mut self, id: &BigInt) -> Result<&mut Table, RunError> {
        self.open
            .get_mut(&index(id)?)
            .ok_or_else(|| invalid("invalid table ID"))
    }
}

fn invalid(reason: impl std::fmt::Display) -> RunError {
    RunError::Abort(format!("std::io::hdf5: {reason:#}").into())
}

fn index(n: &BigInt) -> Result<usize, RunError> {
    usize::try_from(n).map_err(|_| invalid("expected a nonnegative machine-sized integer"))
}

fn names(values: &[Value]) -> Result<Vec<String>, RunError> {
    values
        .iter()
        .map(|v| match v {
            Value::Text(s) => Ok(s.to_string()),
            _ => Err(RunError::InvalidImage),
        })
        .collect()
}

fn indices(values: &[Value]) -> Result<Vec<usize>, RunError> {
    values
        .iter()
        .map(|v| match v {
            Value::Num(n) => index(n),
            _ => Err(RunError::InvalidImage),
        })
        .collect()
}
