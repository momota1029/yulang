//! Native static publishers. Only the small event handlers run in the reader.
use anyhow::{Context, Result, ensure};
use base64::{Engine, prelude::BASE64_STANDARD};
use flate2::{Compression, GzBuilder};
use std::{
    ffi::OsString,
    fs,
    io::Write,
    path::{Path, PathBuf},
};

mod paper;
mod screen;
mod wasm;

pub(super) fn run(is_paper: bool, args: impl Iterator<Item = OsString>) -> Result<()> {
    let mut args = args.peekable();
    let flag = |value: &OsString| value.to_string_lossy().starts_with("--");
    let usage = if is_paper {
        "usage: yumark-app paper [--strip-source] [--slider INITIAL] ARTICLE.yu OUTPUT.html [CHOICE ...]"
    } else {
        "usage: yumark-app web [--precompute | --standalone] APP.yu OUTPUT.html"
    };
    let strip_source = is_paper && args.next_if(|s| s == "--strip-source").is_some();
    let mode = args.next_if(flag).unwrap_or_default();
    let initial = if is_paper && mode == "--slider" {
        Some(
            args.next()
                .context(usage)?
                .into_string()
                .map_err(|_| anyhow::anyhow!(usage))?,
        )
    } else {
        ensure!(
            mode.is_empty() || (!is_paper && (mode == "--precompute" || mode == "--standalone")),
            usage
        );
        None
    };
    let input = PathBuf::from(args.next().context(usage)?);
    let output = PathBuf::from(args.next().context(usage)?);
    ensure!(
        output.extension().is_some_and(|v| v == "html") && input != output,
        usage
    );
    let source = input
        .canonicalize()
        .with_context(|| format!("open {}", input.display()))?;
    ensure!(
        source.is_file() && output.canonicalize().ok().as_ref() != Some(&source),
        usage
    );
    let parent = output
        .parent()
        .filter(|d| !d.as_os_str().is_empty())
        .unwrap_or(Path::new("."))
        .canonicalize()?;
    let dir = tempfile::Builder::new()
        .prefix("yumark-")
        .tempdir_in(&parent)?;
    let temp = dir.path();
    let html = if is_paper {
        let choices = args
            .map(|s| {
                s.into_string()
                    .map_err(|_| anyhow::anyhow!("expected UTF-8 choice"))
            })
            .collect::<Result<Vec<_>>>()?;
        paper::build(&source, temp, &choices, initial.as_deref(), strip_source)?
    } else {
        ensure!(args.next().is_none(), usage);
        screen::build(
            &source,
            &input,
            temp,
            &parent,
            mode.to_str().context(usage)?,
        )?
    };
    publish(temp, &output, html.as_bytes())
}

fn publish(temp: &Path, output: &Path, bytes: &[u8]) -> Result<()> {
    let staged = temp.join("publish");
    fs::write(&staged, bytes)?;
    fs::rename(&staged, output).with_context(|| format!("publish {}", output.display()))?;
    eprintln!("{}  {} bytes", output.display(), bytes.len());
    Ok(())
}

fn escape(text: &str) -> Result<String> {
    ensure!(
        !text.contains('\0'),
        "NUL cannot be represented in a static HTML screen."
    );
    Ok(text
        .replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
        .replace('\r', "&#13;"))
}

fn pack(bytes: &[u8]) -> Result<String> {
    let mut stream = GzBuilder::new()
        .mtime(0)
        .write(Vec::new(), Compression::best());
    stream.write_all(bytes)?;
    Ok(BASE64_STANDARD.encode(stream.finish()?))
}

#[cfg(test)]
mod tests {
    #[test]
    fn preserve_text() {
        assert_eq!(
            super::escape("a<&>\"\r").unwrap(),
            "a&lt;&amp;&gt;&quot;&#13;"
        );
        assert!(super::escape("\0").is_err());
    }
}
