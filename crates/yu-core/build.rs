//! Compile the standard list lookup once. The host only implements
//! the optional lookup, length, integer display and termination.
#[path = "build/index.rs"]
mod index;

fn main() {
    const PRELUDE: &str = "../../lib/std/prelude.yu";
    const LIST: &str = "../../lib/std/list.yu";
    for path in [
        PRELUDE,
        LIST,
        "build.rs",
        "build/index.rs",
        "src/effect/nominal/syntax/case_table.rs",
        "src/effect/nominal/syntax/message.rs",
    ] {
        println!("cargo:rerun-if-changed={path}");
    }
    let prelude = std::fs::read_to_string(PRELUDE).expect(PRELUDE);
    let source = std::fs::read_to_string(LIST).expect(LIST);
    let body = index::compile(&prelude, &source).unwrap_or_else(|e| panic!("{LIST}: {e}"));
    let out = std::path::PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
    std::fs::write(out.join("list_index.rs"), body).expect("write list index expression");
}
