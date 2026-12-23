//! Text is the public interface shared with std::bioc::files and
//! std::bioc::exchange. Keep HDF5 handles local to this executable.
use std::fs::File;
use std::io::{self, BufRead, BufReader, BufWriter, Write};
use std::num::NonZeroUsize;
use std::ops::Range;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, ensure};
use clap::{Args, Parser};
use hdf5::File as H5File;

mod dense;
mod labels;
mod numbers;
mod scales;
mod sparse;

#[derive(Parser)]
#[command(
    version,
    about = "Exchange HDF5 matrices with Yulang numeric tables or Matrix Market"
)]
enum Command {
    /// Read a dense dataset into a keyed CSV or TSV.
    ToText {
        #[command(flatten)]
        table: Table,
        #[command(flatten)]
        selection: Selection,
        /// Row ID dataset path before transpose.
        #[arg(long)]
        row_ids: Option<String>,
        /// Column ID dataset path before transpose.
        #[arg(long)]
        col_ids: Option<String>,
    },
    /// Write a dense dataset from a keyed CSV or TSV.
    FromText(Table),
    /// Extract a CSC or CSR rectangle as Matrix Market coordinates.
    ToMtx {
        #[command(flatten)]
        matrix: Matrix,
        #[command(flatten)]
        selection: Selection,
    },
    /// Build an H5SparseMatrix CSC group from canonical print_mtx output.
    FromMtx(Matrix),
}

#[derive(Args)]
struct Paths {
    /// Input file (- for text on stdin).
    input: PathBuf,
    /// New output file (- for text on stdout).
    output: PathBuf,
}

#[derive(Args)]
struct Table {
    #[command(flatten)]
    paths: Paths,
    #[arg(long, default_value = "/matrix")]
    dataset: String,
    /// Reverse the value dimensions and keep dimnames in R order.
    #[arg(long)]
    hdf5array: bool,
    /// Translate NaN or a marked R integer NA to an empty field. Read blank and NA as NaN.
    #[arg(long)]
    allow_missing: bool,
    /// Exchange R missing values as NA and other NaNs as NaN. Blanks read as NA.
    #[arg(long, conflicts_with = "allow_missing")]
    distinguish_missing: bool,
    #[arg(long, default_value = "64")]
    block_rows: NonZeroUsize,
    #[arg(long)]
    tsv: bool,
}

#[derive(Args)]
struct Matrix {
    #[command(flatten)]
    paths: Paths,
    #[arg(long, default_value = "/matrix")]
    group: String,
    #[arg(long, default_value = "4096")]
    block_entries: NonZeroUsize,
}

#[derive(Args)]
struct Selection {
    /// Transpose before selecting output rows and columns.
    #[arg(long)]
    transpose: bool,
    /// Zero-based half-open output row interval.
    #[arg(long, num_args = 2, value_names = ["START", "STOP"])]
    rows: Vec<usize>,
    /// Zero-based half-open output column interval.
    #[arg(long, num_args = 2, value_names = ["START", "STOP"])]
    cols: Vec<usize>,
}

impl Selection {
    fn ranges(&self, [n, p]: [usize; 2]) -> Result<[Range<usize>; 2]> {
        let (n, p) = if self.transpose { (p, n) } else { (n, p) };
        Ok([interval(&self.rows, n)?, interval(&self.cols, p)?])
    }
}

fn interval(bounds: &[usize], extent: usize) -> Result<Range<usize>> {
    let [start, stop] = bounds else {
        return Ok(0..extent);
    };
    ensure!(
        start <= stop && *stop <= extent,
        "interval [{start},{stop}) outside [0,{extent})"
    );
    Ok(*start..*stop)
}

// Publish a closed, complete file without replacing a concurrent writer.
fn publish(path: &Path, write: impl FnOnce(&Path) -> Result<()>) -> Result<()> {
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    ensure!(
        !path.try_exists()?,
        "output already exists: {}",
        path.display()
    );
    let tmp = tempfile::NamedTempFile::new_in(parent)?.into_temp_path();
    write(&tmp)?;
    tmp.persist_noclobber(path).map_err(|err| err.error)?;
    Ok(())
}

impl Paths {
    fn ingest(&self, write: impl FnOnce(&mut dyn BufRead, &H5File) -> Result<()>) -> Result<()> {
        ensure!(self.output != Path::new("-"), "HDF5 output needs a file");
        let mut input: Box<dyn BufRead> = if self.input == Path::new("-") {
            Box::new(io::stdin().lock())
        } else {
            Box::new(BufReader::new(File::open(&self.input)?))
        };
        publish(&self.output, |tmp| {
            let handle = H5File::create(tmp)?;
            write(&mut *input, &handle)?;
            handle.flush()?;
            handle.close()?;
            Ok(())
        })
    }

    fn extract(&self, read: impl FnOnce(&H5File, &mut dyn Write) -> Result<()>) -> Result<()> {
        ensure!(self.input != Path::new("-"), "HDF5 input needs a file");
        let handle = H5File::open(&self.input)?;
        let export = |out: &mut dyn Write| -> Result<()> {
            let mut buf = BufWriter::new(out);
            read(&handle, &mut buf)?;
            buf.flush()?;
            Ok(())
        };
        if self.output == Path::new("-") {
            export(&mut io::stdout().lock())
        } else {
            publish(&self.output, |tmp| export(&mut File::create(tmp)?))
        }
    }
}

fn main() -> Result<()> {
    let command = Command::parse();
    hdf5::silence_errors(true);
    match command {
        Command::ToText {
            table,
            selection,
            row_ids,
            col_ids,
        } => table.paths.extract(|file, out| {
            let data = file.dataset(&table.dataset)?;
            dense::export(&data, out, &table, &selection, [row_ids, col_ids])
        }),
        Command::FromText(table) => table
            .paths
            .ingest(|input, file| dense::ingest(input, file, &table)),
        Command::ToMtx { matrix, selection } => matrix.paths.extract(|file, out| {
            let group = file.group(&matrix.group)?;
            sparse::export(&group, out, &selection, matrix.block_entries.get())
        }),
        Command::FromMtx(matrix) => matrix
            .paths
            .ingest(|input, file| sparse::ingest(input, file, &matrix)),
    }
    .context("matrix conversion failed")
}
