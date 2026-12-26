//! Standalone CST traversal experiment. Run from the project root.
#[path = "../../../crates/yu-core/src/effect/nominal/syntax/prelude/imports.rs"]
mod imports;
use rowan::{GreenNodeData, NodeOrToken, SyntaxKind as Kind};
use std::{fs, hint::black_box, sync::Arc, time::Instant};
use yu_syntax::{SyntaxNode, parse_file, scan_header};

#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() {
    // Reject a host-only parser or Rowan from Cargo build dependencies.
    use yu_core::effect::nominal::syntax::Cause;
    let _: fn(yu_syntax::SyntaxKind) -> Cause = Cause::Unsupported;
    let prelude = fs::read_to_string("lib/std/prelude.yu").unwrap();
    let testing = fs::read_to_string("lib/std/testing.yu").unwrap();
    let env = Arc::new(
        imports::environment(
            &prelude,
            &scan_header(prelude.as_str().into()),
            Some((&testing, &scan_header(testing.as_str().into()))),
        )
        .unwrap(),
    );
    for file in [
        "examples/stats/regression.yu",
        "lib/std/stats/methods.yu",
        "examples/yumark_paths/main.yu",
        "lib/std/yumark/typeset.yu",
    ] {
        let src: Arc<str> = fs::read_to_string(file).unwrap().into();
        let parsed = parse_file(src.clone(), Arc::new(scan_header(src.clone())), env.clone());
        assert!(parsed.structural_recoveries().is_empty(), "{file}");
        assert!(parsed.syntax_diagnostics().unwrap().is_empty(), "{file}");
        let root = SyntaxNode::new_root(parsed.green().clone());
        assert_eq!(root.text(), src.as_ref());
        compare(file, &root, parsed.green());
    }
}

// One entry per occurrence, even at duplicated offsets. In preorder the
// children start at i + 1 and jumping past a subtree gives the next sibling.
struct Entry<'a, T = ()> {
    fields: T,
    green: &'a GreenNodeData,
    parent: u32,
    start: u32,
    after: u32,
}

const ROOT_PARENT: u32 = u32::MAX;

#[derive(Debug, PartialEq, Eq)]
struct Site(Kind, Option<Kind>, u32, u32);

fn red(root: &SyntaxNode, mut visit: impl FnMut(Site)) {
    for node in root.descendants() {
        let range = node.text_range();
        visit(Site(
            node.kind().into(),
            node.parent().map(|p| p.kind().into()),
            range.start().into(),
            range.end().into(),
        ));
    }
}

// Advance the absolute position once per token. A frame holds only the
// remaining siblings and the index and kind of their direct parent.
fn walk<'a>(
    root: &'a GreenNodeData,
    mut event: impl FnMut(u32, Option<(&'a GreenNodeData, u32, u32, Option<Kind>)>),
) {
    event(0, Some((root, ROOT_PARENT, 0, None)));
    let mut path = vec![(0, root.kind(), root.children())];
    let (mut start, mut id) = (0u32, 0u32);
    while let Some((parent, kind, children)) = path.last_mut() {
        match children.next() {
            Some(NodeOrToken::Token(t)) => start += u32::from(t.text_len()),
            Some(NodeOrToken::Node(child)) => {
                id = id.checked_add(1).unwrap();
                event(id, Some((child, *parent, start, Some(*kind))));
                path.push((id, child.kind(), child.children()));
            }
            None => {
                event(*parent, None);
                path.pop();
            }
        }
    }
}

fn borrowed(root: &GreenNodeData, mut visit: impl FnMut(Site)) {
    walk(root, |_, entry| {
        if let Some((node, _, start, parent)) = entry {
            visit(Site(
                node.kind(),
                parent,
                start,
                start + u32::from(node.text_len()),
            ));
        }
    });
}

fn index<T>(root: &GreenNodeData, fields: impl Fn(&GreenNodeData) -> T) -> Vec<Entry<'_, T>> {
    let mut nodes = Vec::new();
    walk(root, |id, entry| match entry {
        Some((green, parent, start, _)) => nodes.push(Entry {
            fields: fields(green),
            green,
            parent,
            start,
            after: 0,
        }),
        None => nodes[id as usize].after = u32::try_from(nodes.len()).unwrap(),
    });
    nodes
}

fn indexed(nodes: &[Entry<'_>], mut visit: impl FnMut(Site)) {
    for e in nodes {
        let parent = (e.parent != ROOT_PARENT).then(|| nodes[e.parent as usize].green.kind());
        visit(Site(
            e.green.kind(),
            parent,
            e.start,
            e.start + u32::from(e.green.text_len()),
        ));
    }
}

// Keep the same link back to tokens. Copy the kind and byte length
// into the array to avoid chasing green pointers on repeated scans.
fn fields(green: &GreenNodeData) -> (Kind, u32) {
    (green.kind(), green.text_len().into())
}

fn located(nodes: &[Entry<'_, (Kind, u32)>], mut visit: impl FnMut(Site)) {
    for e in nodes {
        let parent = (e.parent != ROOT_PARENT).then(|| nodes[e.parent as usize].fields.0);
        visit(Site(e.fields.0, parent, e.start, e.start + e.fields.1));
    }
}

fn compare(file: &str, root: &SyntaxNode, green: &GreenNodeData) {
    let mut expected = Vec::new();
    red(root, |s| expected.push(s));
    let mut actual = Vec::new();
    borrowed(green, |s| actual.push(s));
    assert_eq!(expected, actual);
    actual.clear();
    let nodes = index(green, |_| ());
    indexed(&nodes, |s| actual.push(s));
    assert_eq!(expected, actual);
    let n = nodes.len();
    assert_eq!(nodes[0].after as usize, n);
    for (i, e) in nodes.iter().enumerate() {
        let mut child = i + 1;
        for raw in e.green.children().filter_map(NodeOrToken::into_node) {
            assert_eq!(nodes[child].parent as usize, i);
            assert!(std::ptr::eq(nodes[child].green, raw));
            child = nodes[child].after as usize;
        }
        assert_eq!(child, e.after as usize);
    }
    let capacity = nodes.capacity() * size_of::<Entry>();
    drop(nodes);
    actual.clear();
    let richer = index(green, fields);
    located(&richer, |s| actual.push(s));
    assert_eq!(expected, actual);
    let larger = richer.capacity() * size_of::<Entry<(Kind, u32)>>();
    drop((richer, actual, expected));
    let (minimum, samples, first) = match std::env::args().nth(1).as_deref() {
        Some("--recheck") => (500_000usize, 5, "red"),
        Some("--fields") => (500_000usize, 3, "fields"),
        None => (100_000usize, 3, "red"),
        _ => panic!("unknown option"),
    };
    let batch = minimum.div_ceil(n);
    for passes in [1, 4] {
        for sample in 0..=samples {
            for position in 0..3 {
                let variant = [first, "green", "flat"][(sample + position) % 3];
                let capacity = if variant == "fields" {
                    larger
                } else {
                    capacity
                };
                let wall = Instant::now();
                let start = cpu();
                for _ in 0..batch {
                    let visit = |s| {
                        black_box(s);
                    };
                    match variant {
                        "red" => {
                            for _ in 0..passes {
                                red(black_box(root), visit)
                            }
                        }
                        "green" => {
                            for _ in 0..passes {
                                borrowed(black_box(green), visit)
                            }
                        }
                        "fields" => {
                            let nodes = index(black_box(green), fields);
                            for _ in 0..passes {
                                located(black_box(&nodes), visit)
                            }
                        }
                        _ => {
                            let nodes = index(black_box(green), |_| ());
                            for _ in 0..passes {
                                indexed(black_box(&nodes), visit)
                            }
                        }
                    }
                }
                let elapsed = cpu() - start;
                let wall = wall.elapsed().as_nanos();
                println!(
                    "{file} {n} {capacity} {batch} {passes} {sample} {position} {variant} {elapsed} {wall}"
                );
            }
        }
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn cpu() -> i64 {
    unsafe extern "C" {
        fn clock_gettime(clock: i32, t: *mut [i64; 2]) -> i32;
    }
    let mut t = [0, 0];
    // SAFETY: Linux x86-64 timespec has two consecutive 64-bit fields.
    assert_eq!(unsafe { clock_gettime(3, &mut t) }, 0);
    t[0] * 1_000_000_000 + t[1]
}
