//! Fixed-size logical tables with an explicit publication boundary.
//! Dataset and file must drop before the temporary name (also on abort).
use std::borrow::Cow;
use std::collections::HashSet;
use std::ops::Range;
use std::path::Path;

use anyhow::{Context, Result, ensure};
use hdf5::{Dataset, File, LocationType};
use ndarray::ArrayView2;

use crate::compressed::Compressed;
use crate::coverage::Coverage;
use crate::numbers::{Missing, Numeric, R_NA, Values};
use crate::{Output, labels};

const SPARSE_WINDOW: usize = 4096;

enum Storage {
    Dense(Dataset, Numeric),
    Sparse(Compressed),
}

pub struct Table {
    storage: Storage,
    file: File,
    staging: Option<(Output, Coverage)>,
    shape: [usize; 2],
    r_order: bool,
}

/// Offsets are local to this row-major block. Only observed entries
/// have numeric content. The two kinds of absent entries stay disjoint.
#[derive(Debug, Default)]
pub struct Block {
    pub values: Vec<f64>,
    pub na: Vec<usize>,
    pub nan: Vec<usize>,
}

impl Table {
    pub fn open(path: &Path, dataset: &str, r_order: bool) -> Result<Self> {
        let file = File::open(path)?;
        let (storage, mut shape, transpose) =
            if file.loc_type_by_name(dataset)? == LocationType::Group {
                let source = Compressed::open(&file.group(dataset)?)?;
                source.validate_unique(SPARSE_WINDOW)?;
                let shape = source.shape();
                let transpose = r_order && source.r_transpose();
                (Storage::Sparse(source), shape, transpose)
            } else {
                let data = file.dataset(dataset)?;
                let numeric = Numeric::of(&data)?;
                let shape = data
                    .shape()
                    .try_into()
                    .ok()
                    .context("expected a two-dimensional dataset")?;
                (Storage::Dense(data, numeric), shape, r_order)
            };
        if transpose {
            shape.reverse();
        }
        Ok(Self {
            storage,
            file,
            staging: None,
            shape,
            r_order: transpose,
        })
    }

    pub fn create(
        path: &Path,
        dataset: &str,
        r_order: bool,
        rows: &[String],
        cols: &[String],
    ) -> Result<Self> {
        let shape = [rows.len(), cols.len()];
        rows.len()
            .checked_mul(cols.len())
            .context("table size overflow")?;
        for ids in [rows, cols] {
            let mut seen = HashSet::new();
            for id in ids {
                labels::check(id, &mut seen)?;
            }
        }
        let output = Output::new(path)?;
        let file = File::create(output.temporary())?;
        let mut dims = shape;
        if r_order {
            dims.reverse();
        }
        let mut builder = file.new_dataset::<f64>().shape(dims);
        if !dims.contains(&0) {
            let mut chunk = [rows.len().min(64), cols.len().min(1024)];
            if r_order {
                chunk.reverse();
            }
            builder = builder.chunk(chunk);
        }
        let data = builder.create(dataset)?;
        data.new_attr::<i32>()
            .create("rhdf5-NA.OK")?
            .write_scalar(&1)?;
        let name = data.name();
        let (parent, base) = name.rsplit_once('/').context("expected a dataset path")?;
        let names = file.create_group(&format!("{parent}/.{base}_dimnames"))?;
        labels::attach(&names, &data, 0, rows, r_order)?;
        labels::attach(&names, &data, 1, cols, r_order)?;
        Ok(Self {
            storage: Storage::Dense(data, Numeric::Real),
            file,
            staging: Some((output, Coverage::default())),
            shape,
            r_order,
        })
    }

    pub fn shape(&self) -> [usize; 2] {
        self.shape
    }

    pub fn ids(&self, axis: usize, range: Range<usize>) -> Result<Vec<String>> {
        let &extent = self.shape.get(axis).context("invalid table axis")?;
        check_range(&range, extent)?;
        match &self.storage {
            Storage::Dense(data, _) => {
                labels::read(data, axis as u32, None, extent, range, self.r_order)
            }
            Storage::Sparse(_) => Ok(range.map(|k| k.to_string()).collect()),
        }
    }

    pub fn read(&self, rows: Range<usize>, cols: Range<usize>) -> Result<Block> {
        let n = self.count(&rows, &cols)?;
        if n == 0 {
            return Ok(Block::default());
        }
        if let Some((_, covered)) = &self.staging {
            ensure!(
                spans(&rows, &cols, self.shape[1]).all(|s| covered.contains(s)),
                "unwritten cells in requested rectangle"
            );
        }
        let (data, numeric) = match &self.storage {
            Storage::Dense(data, numeric) => (data, numeric),
            Storage::Sparse(source) => {
                return Block::from_sparse(source, rows, cols, self.r_order, n);
            }
        };
        let height = rows.len();
        let width = cols.len();
        let range = if self.r_order {
            (cols, rows)
        } else {
            (rows, cols)
        };
        let source = numeric.read(data, range)?;
        // Even in R order a single row or column is already contiguous
        // in the requested order. Keep the allocation from read_slice.
        if (!self.r_order || height == 1 || width == 1)
            && let Values::Real(values) = source
        {
            return Block::from_ordered(values);
        }
        let mut block = Block {
            values: Vec::with_capacity(n),
            ..Default::default()
        };
        for i in 0..height {
            for j in 0..width {
                let k = if self.r_order {
                    j * height + i
                } else {
                    i * width + j
                };
                let value = if let Some(kind) = source.missing(k) {
                    block.mark(block.values.len(), kind);
                    0.0
                } else {
                    source.at(k)?
                };
                block.values.push(value);
            }
        }
        Ok(block)
    }

    pub fn write(&mut self, rows: Range<usize>, cols: Range<usize>, block: Block) -> Result<()> {
        self.write_values(rows, cols, Cow::Owned(block.values), &block.na, &block.nan)
    }

    /// A host can lend its snapshot for a synchronous write. Only
    /// replacing a missing entry needs a mutable copy of borrowed data.
    pub fn write_values(
        &mut self,
        rows: Range<usize>,
        cols: Range<usize>,
        values: Cow<'_, [f64]>,
        na: &[usize],
        nan: &[usize],
    ) -> Result<()> {
        let n = self.count(&rows, &cols)?;
        let Storage::Dense(data, _) = &self.storage else {
            anyhow::bail!("read-only table");
        };
        let (_, covered) = self.staging.as_mut().context("read-only table")?;
        ensure!(values.len() == n, "wrong number of values in rectangle");
        let storage = encode(values, na, nan)?;
        if n == 0 {
            return Ok(());
        }
        let a = ArrayView2::from_shape((rows.len(), cols.len()), &storage)?;
        if self.r_order {
            data.write_slice(
                a.t().as_standard_layout().view(),
                (cols.clone(), rows.clone()),
            )?;
        } else {
            data.write_slice(a, (rows.clone(), cols.clone()))?;
        }
        for part in spans(&rows, &cols, self.shape[1]) {
            covered.insert(part);
        }
        Ok(())
    }

    pub fn save(self) -> Result<()> {
        let (_, covered) = self.staging.as_ref().context("read-only table")?;
        ensure!(
            covered.contains(0..self.shape[0] * self.shape[1]),
            "cannot save an incomplete table"
        );
        drop(self.storage);
        self.file.flush()?;
        self.file.close()?;
        self.staging.context("read-only table")?.0.publish()
    }

    fn count(&self, rows: &Range<usize>, cols: &Range<usize>) -> Result<usize> {
        check_range(rows, self.shape[0])?;
        check_range(cols, self.shape[1])?;
        let n = rows
            .len()
            .checked_mul(cols.len())
            .context("oversized matrix block")?;
        ensure!(n <= isize::MAX as usize / 8, "oversized matrix block");
        Ok(n)
    }
}

impl Block {
    fn mark(&mut self, offset: usize, kind: Missing) {
        match kind {
            Missing::Na => self.na.push(offset),
            Missing::Nan => self.nan.push(offset),
        }
    }

    // Hdf5Tables.sparse_implicit and sparse_stored. Materialize only
    // the requested rectangle. A stored -0.0 must survive as such.
    fn from_sparse(
        source: &Compressed,
        rows: Range<usize>,
        cols: Range<usize>,
        transpose: bool,
        n: usize,
    ) -> Result<Self> {
        let width = cols.len();
        let mut block = Self {
            values: vec![0.0; n],
            ..Default::default()
        };
        source
            .rectangle(rows, cols, transpose)?
            .visit(SPARSE_WINDOW, |i, j, xs, k| {
                let offset = i * width + j;
                if let Some(kind) = xs.missing(k) {
                    block.mark(offset, kind);
                } else {
                    block.values[offset] = xs.at(k)?;
                }
                Ok(())
            })?;
        block.na.sort_unstable();
        block.nan.sort_unstable();
        Ok(block)
    }

    fn from_ordered(mut values: Vec<f64>) -> Result<Self> {
        let mut block = Self::default();
        for (offset, x) in values.iter_mut().enumerate() {
            if !x.is_finite() {
                block.mark(offset, Missing::real(*x).context("nonfinite matrix entry")?);
                *x = 0.0;
            }
        }
        block.values = values;
        Ok(block)
    }
}

fn encode<'a>(mut values: Cow<'a, [f64]>, na: &[usize], nan: &[usize]) -> Result<Cow<'a, [f64]>> {
    ensure!(
        values.iter().all(|x| x.is_finite()),
        "nonfinite matrix entry"
    );
    for (positions, replacement) in [(na, R_NA), (nan, f64::NAN)] {
        for &i in positions {
            ensure!(i < values.len(), "missing offset out of range");
            let x = &mut values.to_mut()[i];
            ensure!(!x.is_nan(), "duplicate missing offset");
            *x = replacement;
        }
    }
    Ok(values)
}

fn check_range(span: &Range<usize>, extent: usize) -> Result<()> {
    ensure!(
        span.start <= span.end && span.end <= extent,
        "interval [{},{}) outside [0,{extent})",
        span.start,
        span.end
    );
    Ok(())
}

// Staged table dimensions have a checked product. Full-width writes
// cover a single interval regardless of the number of rows.
fn spans(
    rows: &Range<usize>,
    cols: &Range<usize>,
    width: usize,
) -> impl Iterator<Item = Range<usize>> {
    let full = cols.len() == width;
    let whole = full.then(|| rows.start * width..rows.end * width);
    let parts = if full { 0..0 } else { rows.clone() };
    whole
        .into_iter()
        .chain(parts.map(move |i| i * width + cols.start..i * width + cols.end))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn borrow_complete_writes_and_only_change_private_storage_for_missing_values() {
        let xs = [1.25, -0.0, 3.5];
        let complete = encode(Cow::Borrowed(&xs), &[], &[]).unwrap();
        assert!(matches!(complete, Cow::Borrowed(_)));
        assert_eq!(complete.as_ptr(), xs.as_ptr());
        let masked = encode(Cow::Borrowed(&xs), &[0], &[2]).unwrap();
        assert_eq!(xs, [1.25, -0.0, 3.5]);
        assert_eq!(masked[0].to_bits(), R_NA.to_bits());
        assert_eq!(masked[1].to_bits(), (-0.0_f64).to_bits());
        assert_eq!(Missing::real(masked[2]), Some(Missing::Nan));
        let owned = xs.to_vec();
        let ptr = owned.as_ptr();
        let masked = encode(Cow::Owned(owned), &[2], &[]).unwrap();
        assert_eq!(masked.as_ptr(), ptr);
        assert!(encode(Cow::Borrowed(&xs), &[2], &[2]).is_err());
        assert!(encode(Cow::Borrowed(&xs), &[], &[3]).is_err());
        assert!(encode(Cow::Borrowed(&[f64::INFINITY]), &[0], &[]).is_err());
    }

    #[test]
    fn ordered_floats_keep_the_source_buffer_and_mask_both_kinds_of_absence() {
        let quiet_na = f64::from_bits(R_NA.to_bits() | (1 << 51));
        let input = vec![-0.0, quiet_na, f64::NAN, 1.25, R_NA];
        let before = input.as_ptr();
        let block = Block::from_ordered(input).unwrap();
        assert_eq!(block.values.as_ptr(), before);
        assert!(block.values[0].is_sign_negative());
        assert_eq!(block.values, [-0.0, 0.0, 0.0, 1.25, 0.0]);
        assert_eq!(block.na, [1, 4]);
        assert_eq!(block.nan, [2]);
        for x in [f64::INFINITY, f64::NEG_INFINITY] {
            assert!(Block::from_ordered(vec![0.0, x]).is_err());
        }
    }
}
