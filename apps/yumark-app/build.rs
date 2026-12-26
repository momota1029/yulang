//! A release embeds the target-independent module, so a reader or an
//! author can move the package without installing a Rust toolchain.
use std::{env, fs, io::BufWriter, path::PathBuf};

fn main() -> std::io::Result<()> {
    println!("cargo:rerun-if-env-changed=YUMARK_WEB_RUNTIME");
    println!("cargo:rustc-check-cfg=cfg(yumark_bundled_web)");
    if env::var("CARGO_CFG_TARGET_FAMILY").as_deref() == Ok("wasm") {
        return Ok(());
    }
    if let Some(path) = env::var_os("YUMARK_WEB_RUNTIME") {
        let path = fs::canonicalize(PathBuf::from(path)).expect("open YUMARK_WEB_RUNTIME");
        println!("cargo:rerun-if-changed={}", path.display());
        // Compress once for the whole distribution. The publisher can
        // reuse these exact gzip bytes on every page.
        let output = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("yumark-web.wasm.gz");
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
        println!("cargo:rustc-cfg=yumark_bundled_web");
    }
    Ok(())
}
