//! Export explicit coordinates in storage order, including duplicates.
use std::io::Write;

use anyhow::Result;
use hdf5::Group;
use yu_hdf5_matrix::compressed::Compressed;

use crate::Selection;

mod ingest;
pub use ingest::ingest;

const HEADER: &str = "%%MatrixMarket matrix coordinate real general";

pub fn export(
    group: &Group,
    out: &mut dyn Write,
    selection: &Selection,
    block: usize,
) -> Result<()> {
    let source = Compressed::open(group)?;
    let [rows, cols] = selection.ranges(source.shape())?;
    let (n, p) = (rows.len(), cols.len());
    let slice = source.rectangle(rows, cols, selection.transpose)?;
    let records = slice.count(block)?;
    writeln!(out, "{HEADER}")?;
    writeln!(out, "{n} {p} {records}")?;
    slice.visit(block, |i, j, values, k| {
        writeln!(out, "{} {} {:?}", i + 1, j + 1, values.at(k)?)?;
        Ok(())
    })
}
