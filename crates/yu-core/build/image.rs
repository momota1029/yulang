//! The two binaries in a distribution use the same core. Bind its
//! private encoding to the compiler sources, bundled modules and flags,
//! including changes in a checkout without a new release tag.
use sha2::{Digest, Sha256};
use std::{env, fs, path::Path, process::Command};

pub(super) fn identify() {
    let mut hash = Sha256::new();
    for path in [
        "build.rs",
        "build",
        "src",
        "Cargo.toml",
        "../yu-syntax/src",
        "../yu-syntax/Cargo.toml",
        "../chasa-recover/src",
        "../chasa-recover/Cargo.toml",
        "../../lib/std",
        "../../Cargo.toml",
        "../../Cargo.lock",
    ] {
        println!("cargo:rerun-if-changed={path}");
        include(&mut hash, Path::new(path));
    }
    let compiler = Command::new(env::var_os("RUSTC").expect("Cargo rustc"))
        .arg("-vV")
        .output()
        .expect("compiler identity");
    assert!(compiler.status.success());
    field(&mut hash, &compiler.stdout);
    let mut settings = env::vars_os()
        .filter(|(key, _)| {
            let key = key.to_string_lossy();
            key.starts_with("CARGO_FEATURE_")
                || key.starts_with("CARGO_CFG_")
                || matches!(&*key, "TARGET" | "PROFILE" | "CARGO_ENCODED_RUSTFLAGS")
        })
        .collect::<Vec<_>>();
    settings.sort();
    for (key, value) in settings {
        field(&mut hash, key.as_encoded_bytes());
        field(&mut hash, value.as_encoded_bytes());
    }
    println!("cargo:rustc-env=YULANG_IMAGE_BUILD={:x}", hash.finalize());
}

fn field(hash: &mut Sha256, bytes: &[u8]) {
    hash.update((bytes.len() as u64).to_le_bytes());
    hash.update(bytes);
}

fn include(hash: &mut Sha256, path: &Path) {
    if path.is_dir() {
        let mut children = fs::read_dir(path)
            .unwrap()
            .map(|e| e.unwrap().path())
            .collect::<Vec<_>>();
        children.sort();
        for child in children {
            include(hash, &child);
        }
    } else {
        field(hash, path.as_os_str().as_encoded_bytes());
        field(hash, &fs::read(path).unwrap());
    }
}
