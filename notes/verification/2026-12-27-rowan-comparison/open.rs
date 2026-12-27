//! Open a new root on the parsed, post-insertion document. No compilation.
#[path = "../../../crates/yu-core/src/effect/nominal/syntax/prelude/imports.rs"]
mod imports;
use std::{
    fmt::Write,
    fs,
    hint::black_box,
    io::{self, BufRead},
    sync::Arc,
    time::Instant,
};
use yu_syntax::{SyntaxNode, parse_file, scan_header};

#[cfg(not(count))]
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

#[cfg(count)]
mod heap {
    include!(env!("ALLOCATOR_RS"));
    pub fn observe(nodes: usize, open: impl FnOnce() -> super::SyntaxNode) {
        ALLOCS.store(0, Relaxed);
        BYTES.store(0, Relaxed);
        LARGEST.store(0, Relaxed);
        let root = open();
        let count = ALLOCS.load(Relaxed);
        let bytes = BYTES.load(Relaxed);
        let largest = LARGEST.load(Relaxed);
        assert_eq!(root.descendants().count(), nodes);
        println!("{nodes} {count} {bytes} {largest}");
    }
}
fn main() {
    let lib = fs::read_to_string("lib/std/prelude.yu").unwrap();
    let test = fs::read_to_string("lib/std/testing.yu").unwrap();
    let env = imports::environment(
        &lib,
        &scan_header(lib.as_str().into()),
        Some((&test, &scan_header(test.as_str().into()))),
    )
    .unwrap();
    let mut src = String::from("our leaf x = 1\n");
    for i in 0..1023 {
        if i == 512 {
            src.push_str("our extra y = false\n");
        }
        writeln!(src, "our f{i} x = leaf x").unwrap();
    }
    src.push_str("say (f1022 0)");
    let src: Arc<str> = src.into();
    let parsed = parse_file(src.clone(), Arc::new(scan_header(src)), Arc::new(env));
    assert!(parsed.syntax_diagnostics().unwrap().is_empty());
    let open = || SyntaxNode::new_root(black_box(parsed.green()).clone());
    let nodes = open().descendants().count();
    #[cfg(count)]
    heap::observe(nodes, open);
    for line in io::stdin().lock().lines() {
        let label = line.unwrap();
        let start = Instant::now();
        for _ in 0..128 {
            drop(black_box(open()));
        }
        println!("{label} {nodes} {}", start.elapsed().as_nanos());
    }
}
