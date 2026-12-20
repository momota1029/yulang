//! Parse the native standard libraries with the bundled prelude. Keep the
//! source for diagnostics and for callers that supply their own operators.
#[path = "../src/effect/nominal/syntax/prelude/imports.rs"]
mod imports;
use std::{path::Path, sync::Arc};
use yu_syntax::{SyntaxEnvironment, SyntaxNode, parse_file, scan_header};

pub fn prepare(out: &Path, prelude: &str) {
    const TESTING: &str = "../../lib/std/testing.yu";
    println!("cargo:rerun-if-changed={TESTING}");
    let testing = std::fs::read_to_string(TESTING).expect(TESTING);
    let header = scan_header(prelude.into());
    let companion = scan_header(testing.as_str().into());
    pack(out, "Prelude", "prelude.yu", prelude.into(), Arc::default());
    let prelude_env = imports::environment(prelude, &header, None).expect("prelude operators");
    pack(
        out,
        "Testing",
        TESTING,
        testing.as_str().into(),
        Arc::new(prelude_env),
    );
    let env = Arc::new(
        imports::environment(prelude, &header, Some((&testing, &companion)))
            .expect("standard operators"),
    );
    macro_rules! scripts {
        ($kind:ident; $($name:ident => $path:literal,)*) => {
            [$(($path, concat!(stringify!($kind), "-", stringify!($name)))),*]
        };
    }
    for (relative, name) in include!("mark_sources.rs")
        .into_iter()
        .chain(include!("module_sources.rs"))
    {
        let path = format!("../../lib/std/{relative}");
        println!("cargo:rerun-if-changed={path}");
        let text: Arc<str> = std::fs::read_to_string(&path).expect(&path).into();
        pack(out, name, &path, text, env.clone());
    }
}

fn pack(out: &Path, name: &str, path: &str, text: Arc<str>, env: Arc<SyntaxEnvironment>) {
    let file = parse_file(text.clone(), Arc::new(scan_header(text.clone())), env);
    assert!(
        file.structural_recoveries().is_empty(),
        "{path}: {:?}",
        file.structural_recoveries().first()
    );
    assert!(
        file.syntax_diagnostics().expect(path).is_empty(),
        "{path}: invalid syntax"
    );
    let root = SyntaxNode::new_root(file.green().clone());
    assert_eq!(root.text(), text.as_ref(), "{path}");
    let mut bytes = Vec::new();
    encode(root, &mut bytes);
    std::fs::write(out.join(format!("{name}.cst")), bytes).expect(path);
}

// The tree is lossless, so tokens need only their byte lengths. The two
// ends of a node and each token share one stream of little-endian words.
fn encode(node: SyntaxNode, bytes: &mut Vec<u8>) {
    let kind = node.kind() as u16;
    assert!(kind < 0x7fff);
    bytes.extend((0x8000 | kind).to_le_bytes());
    for child in node.children_with_tokens() {
        if let Some(token) = child.as_token() {
            let kind = token.kind() as u16;
            // The low five bits hold short lengths. Longer tokens (usually
            // comments) carry their full length in the next two words.
            assert!(kind < 1024);
            let len = u32::try_from(token.text().len()).unwrap();
            bytes.extend(((kind << 5) | len.min(31) as u16).to_le_bytes());
            if len >= 31 {
                bytes.extend(len.to_le_bytes());
            }
        } else {
            encode(child.into_node().unwrap(), bytes);
        }
    }
    bytes.extend(u16::MAX.to_le_bytes());
}
