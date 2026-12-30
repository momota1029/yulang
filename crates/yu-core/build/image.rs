//! The two binaries in a distribution use the same core. Bind its
//! private encoding to the compiler sources, bundled modules and flags,
//! including changes in a checkout without a new release tag.
use sha2::{Digest, Sha256};
use std::{env, fs, path::Path, process::Command};

pub(super) fn identify(out: &Path) {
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
    let build = format!("{:x}", hash.finalize());
    println!("cargo:rustc-env=YULANG_IMAGE_BUILD={build}");
    // Optional second stage of the native release build. No compiler
    // subprocess in build.rs, and no generated blob in the checkout.
    println!("cargo:rerun-if-env-changed=YUAMI_STANDARD_HEADERS");
    let payload = match env::var_os("YUAMI_STANDARD_HEADERS") {
        None => Vec::new(),
        Some(source) => {
            let path = Path::new(&source);
            println!("cargo:rerun-if-changed={}", path.display());
            let image = fs::read(path).expect("read checked standard headers");
            let data = image
                .strip_prefix(build.as_bytes())
                .expect("standard headers from another build");
            let (digest, payload) = data
                .split_at_checked(32)
                .expect("truncated standard headers");
            assert!(
                !payload.is_empty() && digest == &Sha256::digest(payload)[..],
                "invalid standard headers"
            );
            payload.to_vec()
        }
    };
    fs::write(out.join("standard.headers"), payload).expect("embed checked standard headers");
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
