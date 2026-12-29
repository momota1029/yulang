//! A release embeds the target-independent module, so a reader or an
//! author can move the package without installing a Rust toolchain.
use std::{env, fs, io::BufWriter, path::PathBuf};

fn main() -> std::io::Result<()> {
    bundle("YUMARK_WEB_RUNTIME", "yumark-web", "yumark_bundled_web")?;
    bundle(
        "YUMARK_PAPER_RUNTIME",
        "yumark-paper",
        "yumark_bundled_paper",
    )
}

fn bundle(variable: &str, stem: &str, cfg: &str) -> std::io::Result<()> {
    println!("cargo:rerun-if-env-changed={variable}");
    println!("cargo:rustc-check-cfg=cfg({cfg})");
    if env::var("CARGO_CFG_TARGET_FAMILY").as_deref() == Ok("wasm") {
        return Ok(());
    }
    if let Some(path) = env::var_os(variable) {
        let path = fs::canonicalize(PathBuf::from(path))
            .unwrap_or_else(|e| panic!("open {variable}: {e}"));
        println!("cargo:rerun-if-changed={}", path.display());
        // Compress once for the whole distribution. The publisher can
        // reuse these exact gzip bytes on every page.
        let output = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join(format!("{stem}.wasm.gz"));
        let bytes = fs::read(path)?;
        assert!(
            bytes.starts_with(b"\0asm\x01\0\0\0"),
            "expected WebAssembly 1"
        );
        let options = zopfli::Options {
            iteration_count: 5_u64.try_into().unwrap(),
            ..Default::default()
        };
        let mut file = BufWriter::new(fs::File::create(output)?);
        zopfli::compress(options, zopfli::Format::Gzip, bytes.as_slice(), &mut file)?;
        std::io::Write::flush(&mut file)?;
        println!("cargo:rustc-cfg={cfg}");
    }
    Ok(())
}
