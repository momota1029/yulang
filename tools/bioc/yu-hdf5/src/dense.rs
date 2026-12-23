//! A table is streamed in logical row blocks. The R orientation changes
//! the file hyperslab and the in-block stride, never the placement of IDs.
use std::collections::HashSet;
use std::io::{BufRead, Write};
use std::ops::Range;

use anyhow::{Context, Result, ensure};
use hdf5::{Dataset, File};
use ndarray::ArrayView2;

use crate::numbers::{Missing, Numeric, R_NA, number};
use crate::{Selection, Table, labels};

mod records;

pub fn export(
    data: &Dataset,
    out: &mut dyn Write,
    args: &Table,
    select: &Selection,
    [row_ids, col_ids]: [Option<String>; 2],
) -> Result<()> {
    let mut shape: [usize; 2] = data
        .shape()
        .try_into()
        .ok()
        .context("expected a two-dimensional dataset")?;
    let kind = Numeric::of(data)?;
    if args.hdf5array {
        shape.reverse();
    }
    let [rows, cols] = select.ranges(shape)?;
    ensure!(!cols.is_empty(), "no file columns");
    let (r, c) = if select.transpose {
        (&cols, &rows)
    } else {
        (&rows, &cols)
    };
    let y = labels::read(
        data,
        0,
        row_ids.as_deref(),
        shape[0],
        r.clone(),
        args.hdf5array,
    )?;
    let x = labels::read(
        data,
        1,
        col_ids.as_deref(),
        shape[1],
        c.clone(),
        args.hdf5array,
    )?;
    let (names, columns) = if select.transpose { (x, y) } else { (y, x) };
    let flipped = args.hdf5array != select.transpose;
    let sep = if args.tsv { '\t' } else { ',' };
    write!(out, "\"\"")?;
    for name in columns {
        write!(out, "{sep}\"{}\"", name.replace('"', "\"\""))?;
    }
    writeln!(out)?;
    for start in rows.clone().step_by(args.block_rows.get()) {
        let end = rows.end.min(start.saturating_add(args.block_rows.get()));
        let span = if flipped {
            (cols.clone(), start..end)
        } else {
            (start..end, cols.clone())
        };
        let count = (end - start)
            .checked_mul(cols.len())
            .context("oversized matrix block")?;
        ensure!(count <= isize::MAX as usize / 8, "oversized matrix block");
        let block = kind.read(data, span)?;
        for i in 0..end - start {
            let id = &names[start - rows.start + i];
            write!(out, "\"{}\"", id.replace('"', "\"\""))?;
            for j in 0..cols.len() {
                let k = if flipped {
                    j * (end - start) + i
                } else {
                    i * cols.len() + j
                };
                match block.missing(k) {
                    Some(_) if args.allow_missing => write!(out, "{sep}")?,
                    Some(kind) if args.distinguish_missing => {
                        let token = if kind == Missing::Na { "NA" } else { "NaN" };
                        write!(out, "{sep}\"{token}\"")?;
                    }
                    _ => write!(out, "{sep}{:?}", block.at(k)?)?,
                }
            }
            writeln!(out)?;
        }
    }
    Ok(())
}

pub fn ingest(input: &mut dyn BufRead, file: &File, args: &Table) -> Result<()> {
    let delimiter = if args.tsv { b'\t' } else { b',' };
    let mut reader = csv::ReaderBuilder::new()
        .delimiter(delimiter)
        .flexible(true)
        .has_headers(false)
        .from_reader(records::checked(input, delimiter)?);
    let mut record = csv::StringRecord::new();
    ensure!(
        reader.read_record(&mut record)? && record.len() >= 2,
        "expected row names and at least one numeric column"
    );
    let mut seen = HashSet::new();
    let columns: Vec<String> = record.iter().skip(1).map(str::to_owned).collect();
    for id in &columns {
        labels::check(id, &mut seen)?;
    }
    seen.clear();
    let width = columns.len();
    let builder = file.new_dataset::<f64>();
    let chunk_rows = args.block_rows.get().min(64);
    let chunk_cols = width.min(1024);
    let builder = if args.hdf5array {
        builder.shape((width, 0..)).chunk((chunk_cols, chunk_rows))
    } else {
        builder.shape((0.., width)).chunk((chunk_rows, chunk_cols))
    };
    let data = builder.create(args.dataset.as_str())?;
    if args.distinguish_missing {
        data.new_attr::<i32>()
            .create("rhdf5-NA.OK")?
            .write_scalar(&1)?;
    }
    let name = data.name();
    let (parent, base) = name.rsplit_once('/').context("expected a dataset path")?;
    let group = file.create_group(&format!("{parent}/.{base}_dimnames"))?;
    labels::attach(&group, &data, 1, &columns, args.hdf5array)?;
    let mut names = Vec::new();
    let mut block = Vec::new();
    let mut start = 0;
    while reader.read_record(&mut record)? {
        let index = names.len() + 1;
        ensure!(
            record.len() == width + 1,
            "wrong field count in data record {index}"
        );
        labels::check(&record[0], &mut seen)?;
        names.push(record[0].to_owned());
        for s in record.iter().skip(1) {
            let value = match s {
                "" | "NA" if args.distinguish_missing => R_NA,
                "NaN" if args.distinguish_missing => f64::NAN,
                "" | "NA" if args.allow_missing => f64::NAN,
                _ => number(s)
                    .with_context(|| format!("data record {index} contains an invalid value"))?,
            };
            block.push(value);
        }
        if names.len() - start == args.block_rows.get() {
            append(&data, start..names.len(), width, &block, args.hdf5array)?;
            start = names.len();
            block.clear();
        }
    }
    if start < names.len() {
        append(&data, start..names.len(), width, &block, args.hdf5array)?;
    }
    labels::attach(&group, &data, 0, &names, args.hdf5array)
}

fn append(
    ds: &Dataset,
    rows: Range<usize>,
    width: usize,
    block: &[f64],
    flipped: bool,
) -> Result<()> {
    let a = ArrayView2::from_shape((rows.len(), width), block)?;
    if flipped {
        ds.resize((width, rows.end))?;
        ds.write_slice(a.t().as_standard_layout().view(), (.., rows))?;
    } else {
        ds.resize((rows.end, width))?;
        ds.write_slice(a, (rows, ..))?;
    }
    Ok(())
}
