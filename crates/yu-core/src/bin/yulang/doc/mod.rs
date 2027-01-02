//! Generate a portable API reference. Checking the input and rendering
//! the bundled template are separate operations. Never run the input.
use super::{ExitCode, Prelude};
use std::{
    fs,
    io::{self, Write},
    path::{Path, PathBuf},
    process::Command,
};

mod html;
mod index;
#[cfg(feature = "pdf")]
mod paper;

const USAGE: &str =
    "usage: yuami doc [FILE | --std] [--private] [--json | --pdf] [-o PATH] [--open]";
const HELP: &str =
    "Check FILE (default main.yu) and document its pub declarations without running it.
  --std       Document the bundled standard library
  --private   Include our and my declarations
  --json      Write the declaration array to stdout (or -o PATH)
  --pdf       Typeset a PDF with Yumark (requires the pdf feature)
  -o PATH     Destination (default doc/index.html or doc/index.pdf)
  --open      Open the generated HTML or PDF with the system viewer";

#[derive(PartialEq, Eq)]
enum Format {
    Html,
    Json,
    Pdf,
}

pub(super) fn command(args: &[String]) -> Result<ExitCode, String> {
    if matches!(args, [arg] if arg == "--help" || arg == "-h") {
        println!("{USAGE}\n{HELP}");
        return Ok(ExitCode::SUCCESS);
    }
    let mut source = None;
    let mut output = None;
    let mut standard = false;
    let mut private = false;
    let mut open = false;
    let mut format = Format::Html;
    let mut args = args.iter();
    while let Some(s) = args.next() {
        match s.as_str() {
            "--private" if !private => private = true,
            "--std" if !standard && source.is_none() => standard = true,
            "--json" if format == Format::Html => format = Format::Json,
            "--pdf" if format == Format::Html => format = Format::Pdf,
            "--open" if !open => open = true,
            "-o" if output.is_none() => {
                output = Some(PathBuf::from(
                    args.next()
                        .filter(|v| !v.is_empty() && !v.starts_with('-'))
                        .ok_or(USAGE)?,
                ))
            }
            name if !name.is_empty() && !name.starts_with('-') && source.is_none() && !standard => {
                source = Some(Path::new(name))
            }
            _ => return Err(USAGE.into()),
        }
    }
    if format == Format::Json && open {
        return Err(USAGE.into());
    }
    #[cfg(not(feature = "pdf"))]
    if format == Format::Pdf {
        return Err("yuami doc --pdf requires a build with --features syntax,pdf".into());
    }
    let lib = Prelude::standard().map_err(|e| format!("prelude: {e:?}"))?;
    let source = source.unwrap_or(Path::new("main.yu"));
    let entries = if standard {
        index::standard(lib, private)?
    } else {
        let text = fs::read_to_string(source).map_err(|e| format!("{}: {e}", source.display()))?;
        index::source(lib, source, text.into(), private)?
    };
    if format == Format::Json && output.is_none() {
        let mut out = io::BufWriter::new(io::stdout().lock());
        serde_json::to_writer(&mut out, &entries).map_err(|e| e.to_string())?;
        out.write_all(b"\n")
            .and_then(|_| out.flush())
            .map_err(|e| e.to_string())?;
        return Ok(ExitCode::SUCCESS);
    }
    let path = output.unwrap_or_else(|| {
        PathBuf::from(if format == Format::Pdf {
            "doc/index.pdf"
        } else {
            "doc/index.html"
        })
    });
    if path
        .extension()
        .is_some_and(|s| s.eq_ignore_ascii_case("yu"))
        || (!standard && path.exists() && path.canonicalize().ok() == source.canonicalize().ok())
    {
        return Err(format!("refusing to overwrite source {}", path.display()));
    }
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let error = |e| format!("{}: {e}", path.display());
    fs::create_dir_all(parent).map_err(error)?;
    let mut builder = tempfile::Builder::new();
    // Make generated public pages readable by the site's server. Honor
    // the umask, and retain the private default for internal declarations.
    #[cfg(unix)]
    if !private {
        use std::os::unix::fs::PermissionsExt;
        builder.permissions(fs::Permissions::from_mode(0o666));
    }
    let mut tmp = builder
        .suffix(if format == Format::Pdf {
            ".pdf"
        } else {
            ".tmp"
        })
        .tempfile_in(parent)
        .map_err(error)?;
    match format {
        Format::Html => html::render(lib, &entries, standard, &mut tmp)?,
        Format::Json => serde_json::to_writer(&mut tmp, &entries).map_err(|e| e.to_string())?,
        #[cfg(feature = "pdf")]
        Format::Pdf => paper::render(lib, &entries, standard, tmp.path())?,
        #[cfg(not(feature = "pdf"))]
        Format::Pdf => unreachable!(),
    }
    tmp.persist(&path).map_err(|e| error(e.error))?;
    eprintln!("{} declarations in {}", entries.len(), path.display());
    if open {
        show(&path)?;
    }
    Ok(ExitCode::SUCCESS)
}

fn show(path: &Path) -> Result<(), String> {
    let path = path.canonicalize().map_err(|e| e.to_string())?;
    #[cfg(target_os = "macos")]
    let mut cmd = Command::new("open");
    #[cfg(windows)]
    let mut cmd = Command::new("explorer.exe");
    #[cfg(not(any(target_os = "macos", windows)))]
    let mut cmd = Command::new("xdg-open");
    cmd.arg(path)
        .spawn()
        .map_err(|e| format!("opening documentation: {e}"))?;
    Ok(())
}
