//! Native static publishers. Free input loads a checked program on first edit.
use anyhow::{Context, Result, ensure};
use base64::{Engine, prelude::BASE64_STANDARD};
use flate2::{Compression, GzBuilder};
use sha2::{Digest, Sha256};
use std::{
    ffi::OsString,
    fs,
    io::{self, Write},
    path::{Path, PathBuf},
};

mod paper;
mod screen;
mod wasm;

#[derive(Clone, Copy, PartialEq)]
enum WebMode {
    Split,
    Standalone,
    Precompute,
}

/// Write all of a page's immutable dependencies before replacing the HTML.
#[derive(Clone, Copy)]
struct Assets<'a> {
    temp: &'a Path,
    dir: &'a Path,
}

impl Assets<'_> {
    /// A classic script can return data to its own loader even on file: URLs.
    fn part(self, name: &str, payload: impl serde::Serialize) -> Result<String> {
        let mut js = b"document.currentScript.payload = ".to_vec();
        serde_json::to_writer(&mut js, &payload)?;
        js.push(b';');
        self.javascript(name, &js)
    }

    fn javascript(self, name: &str, js: &[u8]) -> Result<String> {
        let digest = format!("{:x}", Sha256::digest(js));
        let path = format!("yumark-{name}-{}.js", &digest[..24]);
        publish(self.temp, &self.dir.join(&path), js)?;
        Ok(path)
    }
}

fn script_tag(files: Option<Assets<'_>>, js: impl std::fmt::Display) -> Result<String> {
    Ok(match files {
        None => format!("<script>{js}</script>"),
        Some(files) => {
            let path = files.javascript("events", js.to_string().as_bytes())?;
            format!(r#"<script src="{path}" defer></script>"#)
        }
    })
}

pub(super) fn run(is_paper: bool, args: impl Iterator<Item = OsString>) -> Result<()> {
    let mut args = args.peekable();
    let usage = if is_paper {
        concat!(
            "usage: yulang paper [--external-js] [--strip-source] [--lazy-data] ARTICLE.yu [[-o] OUTPUT.html]\n",
            "       yulang paper [--external-js] [--strip-source] [--slider INITIAL] ARTICLE.yu [-o] OUTPUT.html CHOICE ...\n",
            "       yulang paper [--standalone | --external-js] [--strip-source] --input [LABEL=]NAME ... [--preset VALUES ...] ARTICLE.yu [[-o] OUTPUT.html]",
        )
    } else {
        "usage: yulang web [--standalone | [--external-js] [--precompute]] APP.yu [[-o] OUTPUT.html]"
    };
    if args.next_if(|s| s == "--help" || s == "-h").is_some() {
        ensure!(args.next().is_none(), usage);
        let options = if is_paper {
            concat!(
                "  --strip-source    Omit source locations. --input still exposes the program.\n",
                "  --lazy-data       Load bounded alternatives from a neighboring script on first change or deep link.\n",
                "  --slider INITIAL  Show a slider over the choices, starting at INITIAL\n",
                "  --input NAME      Edit a named text resource beside the manuscript. Repeat for multiple inputs.\n",
                "                    Use LABEL=NAME to name its field. The article and initial data become public.\n",
                "  --preset VALUES   Precompute comma-separated values for numeric inputs in order. Repeat as needed.\n",
                "  --standalone      Embed the input runtime. Split pages load it on the first uncached edit.\n",
                "Without choices or --input, paper precomputes bounded controls declared with std::mark::inputs.\n",
                "By default those controls and their alternatives travel in the same HTML file.\n",
                "Free input with --external-js needs HTTP(S) and a Worker that allows WebAssembly.",
            )
        } else {
            "  --precompute  Store a finite button-only app without WebAssembly\n  --standalone  Embed the runtime for free input in one HTML file\nBy default the first interaction loads two neighboring JavaScript files.\nFree input with --external-js needs HTTP(S) and a Worker that allows WebAssembly."
        };
        if let Err(error) = writeln!(
            io::stdout().lock(),
            "{usage}\nThe default output is the input path with the extension .html.\n  --external-js  Write scripts to neighboring files instead of inline\n{options}"
        ) && error.kind() != io::ErrorKind::BrokenPipe
        {
            return Err(error.into());
        }
        return Ok(());
    }
    let mut external = false;
    let mut strip_source = false;
    let mut lazy_data = false;
    let mut initial = None;
    let mut inputs = paper::Inputs::default();
    let mut mode = WebMode::Split;
    while let Some(flag) = args.next_if(|s| s.to_string_lossy().starts_with("--")) {
        match flag.to_str() {
            Some("--external-js") if !external && mode != WebMode::Standalone => external = true,
            Some("--strip-source") if is_paper && !strip_source => strip_source = true,
            Some("--lazy-data") if is_paper && !lazy_data => lazy_data = true,
            Some("--input") if is_paper && initial.is_none() => {
                inputs.fields.push(
                    args.next()
                        .and_then(|s| s.into_string().ok())
                        .context(usage)?,
                );
            }
            Some("--preset") if is_paper && initial.is_none() => {
                inputs.presets.push(
                    args.next()
                        .and_then(|s| s.into_string().ok())
                        .context(usage)?,
                );
            }
            Some("--slider") if is_paper && initial.is_none() && inputs.fields.is_empty() => {
                initial = Some(
                    args.next()
                        .and_then(|s| s.into_string().ok())
                        .context(usage)?,
                );
            }
            Some("--precompute") if !is_paper && mode == WebMode::Split => {
                mode = WebMode::Precompute
            }
            Some("--standalone") if mode == WebMode::Split && !external => {
                mode = WebMode::Standalone
            }
            _ => anyhow::bail!(usage),
        }
    }
    let input = PathBuf::from(args.next().context(usage)?);
    let output = match args.next() {
        Some(s) if s == "-o" => PathBuf::from(args.next().context(usage)?),
        Some(s) => PathBuf::from(s),
        None => input.with_extension("html"),
    };
    ensure!(
        output.extension().is_some_and(|v| v == "html") && input != output,
        usage
    );
    if lazy_data {
        ensure!(
            initial.is_none() && inputs.fields.is_empty() && args.peek().is_none(),
            usage
        );
    }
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
    let assets = Assets { temp, dir: &parent };
    let html = if !inputs.fields.is_empty() {
        ensure!(args.next().is_none(), usage);
        paper::editable(
            &source,
            &output,
            assets,
            &inputs,
            mode,
            strip_source,
            external,
        )?
    } else if is_paper {
        ensure!(mode == WebMode::Split && inputs.presets.is_empty(), usage);
        let choices = args
            .map(|s| {
                s.into_string()
                    .map_err(|_| anyhow::anyhow!("expected UTF-8 choice"))
            })
            .collect::<Result<Vec<_>>>()?;
        paper::build(
            &source,
            temp,
            &choices,
            initial.as_deref(),
            paper::Output {
                strip: strip_source,
                scripts: external.then_some(assets),
                data: lazy_data.then_some(assets),
            },
        )?
    } else {
        ensure!(args.next().is_none(), usage);
        screen::build(&source, &input, assets, mode, external)?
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
