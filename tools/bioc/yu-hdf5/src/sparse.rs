//! Sparse rectangles in storage order. Only a cut across the minor
//! axis needs a preliminary pass over indices for the Matrix Market count.
use std::io::Write;
use std::ops::Range;

use anyhow::{Context, Result, bail, ensure};
use hdf5::types::TypeDescriptor;
use hdf5::{Container, Dataset, Group};

use crate::numbers::{Numeric, integers};
use crate::{Selection, labels};

mod ingest;
pub use ingest::ingest;

const HEADER: &str = "%%MatrixMarket matrix coordinate real general";

fn extents(dims: &Container) -> Result<[usize; 2]> {
    ensure!(
        dims.shape() == [2],
        "expected two nonnegative integer extents"
    );
    let pair = integers(dims, None)?;
    ensure!(
        pair.iter().all(|&v| i64::try_from(v).is_ok()),
        "extents must be below 2^63"
    );
    pair.try_into()
        .ok()
        .context("expected two nonnegative integer extents")
}

fn layout(group: &Group) -> Result<(bool, [usize; 2])> {
    let attrs = group.attr_names()?;
    let has = |key| attrs.iter().any(|x| x == key);
    let native = group.link_exists("shape");
    let encoded = has("shape") || has("encoding-type");
    let sparse = has("h5sparse_format") || has("h5sparse_shape");
    match (native, encoded, sparse) {
        (true, false, false) => {
            let dims = group.dataset("shape")?;
            Ok((true, extents(&dims)?))
        }
        (false, true, false) => {
            ensure!(
                labels::tag(group, "encoding-version")? == "0.1.0",
                "unsupported sparse encoding version"
            );
            let csc = match labels::tag(group, "encoding-type")?.as_str() {
                "csr_matrix" => false,
                "csc_matrix" => true,
                _ => bail!("expected a CSR or CSC encoding"),
            };
            let dims = group.attr("shape")?;
            Ok((csc, extents(&dims)?))
        }
        (false, false, true) => {
            let csc = match labels::tag(group, "h5sparse_format")?.as_str() {
                "csr" => false,
                "csc" => true,
                _ => bail!("expected CSR or CSC"),
            };
            let dims = group.attr("h5sparse_shape")?;
            Ok((csc, extents(&dims)?))
        }
        _ => bail!("expected one unambiguous sparse shape and format"),
    }
}

fn positions(group: &Group, name: &str) -> Result<Dataset> {
    let v = group.dataset(name)?;
    let kind = v.dtype()?.to_descriptor()?;
    ensure!(
        v.ndim() == 1
            && matches!(
                kind,
                TypeDescriptor::Integer(_) | TypeDescriptor::Unsigned(_)
            ),
        "invalid {name} vector"
    );
    Ok(v)
}

fn pointer(offsets: &Dataset, k: usize) -> Result<usize> {
    Ok(integers(offsets, Some(k..k + 1))?[0])
}

fn spans(span: Range<usize>, block: usize) -> impl Iterator<Item = Range<usize>> {
    let end = span.end;
    span.step_by(block)
        .map(move |lo| lo..end.min(lo.saturating_add(block)))
}

pub fn export(
    group: &Group,
    out: &mut dyn Write,
    selection: &Selection,
    block: usize,
) -> Result<()> {
    let (csc, shape) = layout(group)?;
    let [rows, cols] = selection.ranges(shape)?;
    let (extent, width) = if csc {
        (shape[1], shape[0])
    } else {
        (shape[0], shape[1])
    };
    let by_col = csc != selection.transpose;
    let (major, minor) = if by_col {
        (&cols, &rows)
    } else {
        (&rows, &cols)
    };
    let ptr = positions(group, "indptr")?;
    let ids = positions(group, "indices")?;
    let values = group.dataset("data")?;
    let numeric = Numeric::of(&values)?;
    ensure!(values.ndim() == 1, "invalid data vector");
    let nnz = values.size();
    ensure!(
        ids.size() == nnz
            && extent.checked_add(1) == Some(ptr.size())
            && pointer(&ptr, 0)? == 0
            && pointer(&ptr, extent)? == nnz,
        "inconsistent sparse vector lengths or endpoints"
    );
    let start = pointer(&ptr, major.start)?;
    let stop = pointer(&ptr, major.end)?;
    ensure!(start <= stop && stop <= nnz, "invalid sparse pointer");
    let indices = |span| -> Result<Vec<usize>> {
        let indices = integers(&ids, Some(span))?;
        ensure!(
            indices.iter().all(|&i| i < width),
            "sparse index out of bounds"
        );
        Ok(indices)
    };
    let records = if *minor == (0..width) {
        stop - start
    } else {
        let mut total = 0;
        for span in spans(start..stop, block) {
            total += indices(span)?
                .into_iter()
                .filter(|i| minor.contains(i))
                .count();
        }
        total
    };
    writeln!(out, "{HEADER}")?;
    writeln!(out, "{} {} {records}", rows.len(), cols.len())?;
    for part in spans(major.clone(), block) {
        let offsets = integers(&ptr, Some(part.start..part.end + 1))?;
        let first = offsets[0];
        let last = offsets[part.len()];
        ensure!(
            first >= start && last <= stop && offsets.is_sorted(),
            "invalid sparse pointer"
        );
        let mut j = 0;
        for span in spans(first..last, block) {
            let rows = indices(span.clone())?;
            let xs = numeric.read(&values, span.clone())?;
            for (offset, i) in rows.into_iter().enumerate() {
                if !minor.contains(&i) {
                    continue;
                }
                // Skip empty runs and keep the cursor across block cuts.
                while offsets[j + 1] <= span.start + offset {
                    j += 1;
                }
                let u = part.start + j - major.start + 1;
                let v = i - minor.start + 1;
                let (row, col) = if by_col { (v, u) } else { (u, v) };
                writeln!(out, "{row} {col} {:?}", xs.at(offset)?)?;
            }
        }
    }
    Ok(())
}
