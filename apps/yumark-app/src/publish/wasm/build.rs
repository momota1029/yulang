//! Build from a source checkout when the executable has no bundled runtime.
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use std::{
    env,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

pub(super) fn compile(alias: &str, target: &str) -> Result<(Vec<u8>, String)> {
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
        .arg(alias)
        .stderr(Stdio::inherit())
        .output()?;
    ensure!(output.status.success(), "Cargo could not build {target}.");
    for line in String::from_utf8(output.stdout)?.lines() {
        let item: Value = serde_json::from_str(line)?;
        if item["reason"] == "compiler-artifact" && item["target"]["name"] == target {
            for file in item["filenames"]
                .as_array()
                .context("expected artifact paths")?
            {
                if let Some(path) = file.as_str().filter(|s| s.ends_with(".wasm")) {
                    let wasm = std::fs::read(path)?;
                    let code = super::pack(&wasm)?;
                    return Ok((wasm, code));
                }
            }
        }
    }
    anyhow::bail!("Cargo did not report a Yumark Wasm artifact.")
}
