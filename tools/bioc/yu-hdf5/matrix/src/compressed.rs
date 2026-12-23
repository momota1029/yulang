//! Sparse reads for the native host and the Matrix Market converter.
//! A file records consecutive columns (CSC) or rows (CSR). The major
//! coordinate is chosen by pointers, and the minor one by indices.
use std::collections::HashSet;
use std::ops::Range;

use anyhow::{Context, Result, bail, ensure};
use hdf5::types::TypeDescriptor;
use hdf5::{Container, Dataset, Group};

use crate::labels;
use crate::numbers::{Numeric, Values, integers};

struct Layout {
    csc: bool,
    shape: [usize; 2],
    r_transpose: bool,
}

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

fn layout(group: &Group) -> Result<Layout> {
    let attrs = group.attr_names()?;
    let has = |key| attrs.iter().any(|x| x == key);
    let native = group.link_exists("shape");
    let encoded = has("shape") || has("encoding-type");
    let sparse = has("h5sparse_format") || has("h5sparse_shape");
    match (native, encoded, sparse) {
        (true, false, false) => {
            let dims = group.dataset("shape")?;
            Ok(Layout {
                csc: true,
                shape: extents(&dims)?,
                r_transpose: false,
            })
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
            Ok(Layout {
                csc,
                shape: extents(&dims)?,
                r_transpose: true,
            })
        }
        (false, false, true) => {
            let csc = match labels::tag(group, "h5sparse_format")?.as_str() {
                "csr" => false,
                "csc" => true,
                _ => bail!("expected CSR or CSC"),
            };
            let dims = group.attr("h5sparse_shape")?;
            Ok(Layout {
                csc,
                shape: extents(&dims)?,
                r_transpose: true,
            })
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

pub struct Compressed {
    layout: Layout,
    ptr: Dataset,
    ids: Dataset,
    values: Dataset,
    numeric: Numeric,
    width: usize,
}

impl Compressed {
    pub fn open(group: &Group) -> Result<Self> {
        let layout = layout(group)?;
        let [n, p] = layout.shape;
        let (extent, width) = if layout.csc { (p, n) } else { (n, p) };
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
        Ok(Self {
            layout,
            ptr,
            ids,
            values,
            numeric,
            width,
        })
    }

    pub fn shape(&self) -> [usize; 2] {
        self.layout.shape
    }

    /// H5SparseMatrix keeps the native shape dataset in order and
    /// transposes the attribute-based formats.
    pub fn r_transpose(&self) -> bool {
        self.layout.r_transpose
    }

    /// Hdf5Tables.sparse_duplicate. Validate the entire index on open
    /// before consulting data or returning any part of a direct table.
    /// An ordered segment needs only its preceding index. On the first
    /// inversion, replay that segment's prefix into a set, then check
    /// the rest of the segment against it. No allocation by axis length.
    pub(crate) fn validate_unique(&self, block: usize) -> Result<()> {
        let [rows, cols] = self.shape();
        let mut current = None;
        let mut first = 0;
        let mut last = 0;
        let mut seen = None;
        self.rectangle(0..rows, 0..cols, false)?
            .coordinates(block, |major, minor, k| {
                if current != Some(major) {
                    current = Some(major);
                    first = k;
                    seen = None;
                } else {
                    ensure!(minor != last, "duplicate sparse coordinate at entry {k}");
                    if minor < last && seen.is_none() {
                        let mut prefix = HashSet::new();
                        for span in spans(first..k, block) {
                            prefix.extend(self.indices(span)?);
                        }
                        seen = Some(prefix);
                    }
                    if let Some(set) = &mut seen {
                        ensure!(
                            set.insert(minor),
                            "duplicate sparse coordinate at entry {k}"
                        );
                    }
                }
                last = minor;
                Ok(())
            })
    }

    fn indices(&self, span: Range<usize>) -> Result<Vec<usize>> {
        let xs = integers(&self.ids, Some(span))?;
        ensure!(
            xs.iter().all(|&i| i < self.width),
            "sparse index out of bounds"
        );
        Ok(xs)
    }

    pub fn rectangle(
        &self,
        rows: Range<usize>,
        cols: Range<usize>,
        transpose: bool,
    ) -> Result<Rectangle<'_>> {
        let by_col = self.layout.csc != transpose;
        let (major, minor) = if by_col { (cols, rows) } else { (rows, cols) };
        ensure!(
            major.start <= major.end
                && major.end < self.ptr.size()
                && minor.start <= minor.end
                && minor.end <= self.width,
            "invalid sparse interval"
        );
        let start = pointer(&self.ptr, major.start)?;
        let stop = pointer(&self.ptr, major.end)?;
        ensure!(
            start <= stop && stop <= self.values.size(),
            "invalid sparse pointer"
        );
        Ok(Rectangle {
            source: self,
            major,
            minor,
            entries: start..stop,
            by_col,
        })
    }
}

pub struct Rectangle<'a> {
    source: &'a Compressed,
    major: Range<usize>,
    minor: Range<usize>,
    entries: Range<usize>,
    by_col: bool,
}

impl Rectangle<'_> {
    /// Only a cut across the minor axis requires a preliminary count.
    pub fn count(&self, block: usize) -> Result<usize> {
        ensure!(block > 0, "nonpositive sparse block size");
        if self.minor == (0..self.source.width) {
            return Ok(self.entries.len());
        }
        let mut total = 0;
        for span in spans(self.entries.clone(), block) {
            total += self
                .source
                .indices(span)?
                .into_iter()
                .filter(|i| self.minor.contains(i))
                .count();
        }
        Ok(total)
    }

    // Stream indices separately so that opening a table can check
    // coordinates without touching numerical payloads.
    fn coordinates(
        &self,
        block: usize,
        mut visit: impl FnMut(usize, usize, usize) -> Result<()>,
    ) -> Result<()> {
        ensure!(block > 0, "nonpositive sparse block size");
        for part in spans(self.major.clone(), block) {
            let offsets = integers(&self.source.ptr, Some(part.start..part.end + 1))?;
            let first = offsets[0];
            let last = offsets[part.len()];
            ensure!(
                first >= self.entries.start && last <= self.entries.end && offsets.is_sorted(),
                "invalid sparse pointer"
            );
            let mut j = 0;
            for span in spans(first..last, block) {
                let indices = self.source.indices(span.clone())?;
                for (k, i) in span.zip(indices) {
                    if !self.minor.contains(&i) {
                        continue;
                    }
                    while offsets[j + 1] <= k {
                        j += 1;
                    }
                    visit(part.start + j, i, k)?;
                }
            }
        }
        Ok(())
    }

    /// Visit local zero-based coordinates in storage order. Convert
    /// just the selected values, keeping integer inputs exact until then.
    pub fn visit(
        &self,
        block: usize,
        mut visit: impl FnMut(usize, usize, &Values, usize) -> Result<()>,
    ) -> Result<()> {
        let mut window = 0..0;
        let mut values = None;
        self.coordinates(block, |major, minor, k| {
            if !window.contains(&k) {
                window = k..self.entries.end.min(k.saturating_add(block));
                values = Some(
                    self.source
                        .numeric
                        .read(&self.source.values, window.clone())?,
                );
            }
            let u = major - self.major.start;
            let v = minor - self.minor.start;
            let (row, col) = if self.by_col { (v, u) } else { (u, v) };
            visit(
                row,
                col,
                values.as_ref().context("missing sparse window")?,
                k - window.start,
            )
        })
    }
}
