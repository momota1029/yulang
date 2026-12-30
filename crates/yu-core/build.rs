//! Prepare the standard list lookup and native standard library syntax.
#[path = "build/floats.rs"]
mod floats;
#[path = "build/image.rs"]
mod image;
#[path = "build/index.rs"]
mod index;
#[path = "build/integers.rs"]
mod integers;
#[path = "build/mark.rs"]
mod mark;
#[path = "build/scalar.rs"]
mod scalar;

fn main() {
    const PRELUDE: &str = "../../lib/std/prelude.yu";
    const LIST: &str = "../../lib/std/list.yu";
    for path in [
        PRELUDE,
        LIST,
        "build.rs",
        "build/index.rs",
        "build/floats.rs",
        "build/integers.rs",
        "build/scalar.rs",
        "src/recursive/branch/vm/primitive/float/signature.rs",
        "build/mark.rs",
        "build/mark_sources.rs",
        "build/module_sources.rs",
        "src/effect/nominal/syntax/prelude/imports.rs",
        "src/effect/nominal/syntax/case_table.rs",
        "src/effect/nominal/syntax/message.rs",
        "src/effect/nominal/syntax/message/heredoc.rs",
    ] {
        println!("cargo:rerun-if-changed={path}");
    }
    let prelude = std::fs::read_to_string(PRELUDE).expect(PRELUDE);
    let source = std::fs::read_to_string(LIST).expect(LIST);
    let body = index::compile(&prelude, &source).unwrap_or_else(|e| panic!("{LIST}: {e}"));
    let out = std::path::PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
    if std::env::var_os("CARGO_FEATURE_SYNTAX").is_some() {
        let native = !std::env::var("CARGO_CFG_TARGET_FAMILY")
            .unwrap_or_default()
            .split(',')
            .any(|family| family == "wasm");
        if native {
            image::identify(&out);
        }
        mark::prepare(&out, &prelude, native);
    }
    std::fs::write(out.join("list_index.rs"), body).expect("write list index expression");
}
