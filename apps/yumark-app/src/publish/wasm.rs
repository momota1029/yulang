//! Freeze the checked app with Wizer. HTML is written only if both
//! compilers agree about the initial screen and its revision.
use super::{pack, publish};
use anyhow::{Context, Result, ensure};
use base64::{Engine, prelude::BASE64_STANDARD};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    env,
    fmt::Write as _,
    fs,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};
use yumark_app::App;

pub(super) fn loader(
    source: &str,
    app: &App,
    temp: &Path,
    dir: &Path,
    standalone: bool,
) -> Result<String> {
    let version = Command::new("wasm-bindgen")
        .arg("--version")
        .output()
        .context("Install wasm-bindgen-cli 0.2.130 for Wasm apps.")?;
    ensure!(
        version.status.success()
            && String::from_utf8_lossy(&version.stdout).trim() == "wasm-bindgen 0.2.130",
        "Expected wasm-bindgen 0.2.130."
    );
    let raw = compile()?;
    let wat = temp.join("input.wat");
    let expected = app.screen_json().map_err(anyhow::Error::msg)?;
    fs::write(&wat, input_module(source.as_bytes(), expected.as_bytes())?)?;
    let prepared = temp.join("prepared.wasm");
    let wizer = env::var_os("WIZER").unwrap_or_else(|| "wizer".into());
    let ok = Command::new(wizer)
        .arg("--preload")
        .arg(format!("yumark={}", wat.display()))
        .args(["-f", "wizer.initialize", "-o"])
        .arg(&prepared)
        .arg(raw)
        .status()
        .context("Install the Wizer executable or set WIZER.")?;
    ensure!(
        ok.success(),
        "Wizer could not prepare a matching initial screen."
    );
    let ok = Command::new("wasm-bindgen")
        .args([
            "--target",
            "web",
            "--no-typescript",
            "--remove-name-section",
            "--out-name",
            "app",
            "--out-dir",
        ])
        .arg(temp)
        .arg(prepared)
        .status()?;
    ensure!(ok.success(), "wasm-bindgen failed");
    let module = BASE64_STANDARD.encode(fs::read(temp.join("app.js"))?);
    let worker = format!(
        "const runtime = \"data:text/javascript;base64,{module}\";\n{}",
        include_str!("../../web/worker.js")
    );
    let wasm = fs::read(temp.join("app_bg.wasm"))?;
    if standalone {
        let data = serde_json::to_string(&(worker, [pack(&wasm)?]))?.replace('<', "\\u003c");
        return Ok(format!("function loadRuntime() {{ boot(...{data}); }}"));
    }
    // Publish content-addressed parts before switching the page that uses them.
    let part = |name: &str, data: String| -> Result<String> {
        let js = format!("document.currentScript.payload = {data};");
        let digest = format!("{:x}", Sha256::digest(js.as_bytes()));
        let path = format!("yumark-{name}-{}.js", &digest[..24]);
        publish(temp, &dir.join(&path), js.as_bytes())?;
        Ok(path)
    };
    let [head, code, tail] = split_code(&wasm)?;
    let files = [
        part("code", serde_json::to_string(&pack(code)?)?)?,
        part(
            "app",
            serde_json::to_string(&(worker, pack(head)?, pack(tail)?))?,
        )?,
    ];
    Ok(format!(
        "const runtimeParts = {};\n{}",
        serde_json::to_string(&files)?,
        include_str!("../../web/loader.js")
    ))
}

fn compile() -> Result<PathBuf> {
    let root = env::var_os("YULANG_ROOT")
        .map(PathBuf::from)
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
        .canonicalize()?;
    let mut flags: Vec<_> = if let Ok(flags) = env::var("CARGO_ENCODED_RUSTFLAGS") {
        flags
            .split('\x1f')
            .filter(|f| !f.is_empty())
            .map(String::from)
            .collect()
    } else {
        env::var("RUSTFLAGS")
            .unwrap_or_default()
            .split_whitespace()
            .map(String::from)
            .collect()
    };
    if let Some(home) = env::home_dir() {
        flags.push(format!("--remap-path-prefix={}=/home", home.display()));
    }
    flags.push(format!("--remap-path-prefix={}=/yulang", root.display()));
    let output = Command::new("cargo")
        .current_dir(root)
        .env("CARGO_ENCODED_RUSTFLAGS", flags.join("\x1f"))
        .args([
            "rustc",
            "--locked",
            "--release",
            "--target",
            "wasm32-unknown-unknown",
            "--message-format=json-render-diagnostics",
            "-p",
            "yumark-app",
            "--example",
            "yumark_web",
            "--",
            "-C",
            "link-arg=-z",
            "-C",
            "link-arg=stack-size=16777216",
        ])
        .stderr(Stdio::inherit())
        .output()?;
    ensure!(output.status.success(), "Cargo could not build yumark_web.");
    for line in String::from_utf8(output.stdout)?.lines() {
        let item: Value = serde_json::from_str(line)?;
        if item["reason"] == "compiler-artifact" && item["target"]["name"] == "yumark_web" {
            for file in item["filenames"]
                .as_array()
                .context("expected artifact paths")?
            {
                if let Some(path) = file.as_str().filter(|s| s.ends_with(".wasm")) {
                    return Ok(path.into());
                }
            }
        }
    }
    anyhow::bail!("Cargo did not report a Yumark Wasm artifact.")
}

// No interpolation of untrusted WAT. Quote all bytes, including newlines.
fn input_module(source: &[u8], frame: &[u8]) -> Result<String> {
    let size = source
        .len()
        .checked_add(frame.len())
        .context("input size overflow")?;
    ensure!(
        u32::try_from(size).is_ok(),
        "Wasm preload exceeds 32-bit memory"
    );
    let mut wat = format!("(module (memory {}) ", size.div_ceil(65536));
    for (name, offset, bytes) in [("input", 0, source), ("frame", source.len(), frame)] {
        write!(wat, "(data (i32.const {offset}) \"")?;
        for b in bytes {
            write!(wat, "\\{b:02x}")?;
        }
        write!(
            wat,
            "\") (func (export \"{name}_len\") (result i32) i32.const {}) ",
            bytes.len()
        )?;
        write!(
            wat,
            "(func (export \"{name}_byte\") (param i32) (result i32) local.get 0 i32.const {offset} i32.add i32.load8_u) "
        )?;
    }
    wat.push(')');
    Ok(wat)
}

// Only visit section boundaries in the validated output. Preserve the
// id, LEB128 length and contents exactly when sharing the code section.
fn split_code(wasm: &[u8]) -> Result<[&[u8]; 3]> {
    ensure!(
        wasm.starts_with(b"\0asm\x01\0\0\0"),
        "Expected a Wasm module"
    );
    let mut at = 8;
    while at < wasm.len() {
        let start = at;
        let id = wasm[at];
        at += 1;
        let mut len = 0usize;
        let mut shift = 0;
        loop {
            let byte = *wasm.get(at).context("truncated Wasm length")?;
            ensure!(
                shift < 28 || (shift == 28 && byte <= 15),
                "invalid Wasm length"
            );
            len |= usize::from(byte & 127) << shift;
            at += 1;
            if byte & 128 == 0 {
                break;
            }
            shift += 7;
        }
        at = at
            .checked_add(len)
            .filter(|&end| end <= wasm.len())
            .context("truncated Wasm section")?;
        if id == 10 {
            return Ok([&wasm[..start], &wasm[start..at], &wasm[at..]]);
        }
    }
    anyhow::bail!("Missing Wasm code section")
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn preserve_complete_code_section() {
        let bytes = b"\0asm\x01\0\0\0\x01\x01\x00\x0a\x81\x00\x00\x0b\x01\x00";
        let parts = split_code(bytes).unwrap();
        assert_eq!(parts[1], b"\x0a\x81\x00\x00");
        assert_eq!(parts.concat(), bytes);
        assert!(split_code(&bytes[..14]).is_err());
    }
    #[test]
    fn preload_is_byte_oriented() {
        let src = "\"λ\n";
        let wat = input_module(src.as_bytes(), b"x").unwrap();
        assert!(wat.contains("\\22\\ce\\bb\\0a"));
        assert!(wat.contains("(data (i32.const 4) \"\\78\")"));
    }
}
