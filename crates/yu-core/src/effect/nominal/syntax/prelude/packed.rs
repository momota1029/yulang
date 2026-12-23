// The prelude has no imports. The testing operators see only the prelude.
// Every other module sees both operator headers.
pub(super) fn bootstrap() -> (rowan::GreenNode, rowan::GreenNode) {
    (
        restore(
            super::PRELUDE,
            include_bytes!(concat!(env!("OUT_DIR"), "/Prelude.cst")),
        ),
        restore(
            super::TESTING,
            include_bytes!(concat!(env!("OUT_DIR"), "/Testing.cst")),
        ),
    )
}

// Only consumes the matching, build-generated tree in this binary. No file
// lookup, platform-dependent layout or pointers from the build host.
pub(super) fn restore(mut text: &str, image: &[u8]) -> rowan::GreenNode {
    use rowan::{GreenNode, GreenToken, NodeOrToken, SyntaxKind};
    // A definition consumes its children and leaves one completed element.
    // A reference leaves the same element at a new position and consumes
    // its full span in the source. See build/mark.rs for the inverse.
    let mut table: Vec<NodeOrToken<GreenNode, GreenToken>> = Vec::new();
    let mut stack = Vec::new();
    let mut words = image
        .chunks_exact(2)
        .map(|w| u16::from_le_bytes([w[0], w[1]]));
    while let Some(tag) = words.next() {
        let mask = if tag < 0x8000 { 0x7fff } else { 15 };
        let n = if tag & mask == mask {
            usize::from(words.next().unwrap()) | (usize::from(words.next().unwrap()) << 16)
        } else {
            usize::from(tag & mask)
        };
        if tag < 0x8000 {
            text = &text[usize::from(table[n].text_len())..];
            stack.push(n);
            continue;
        }
        let kind = SyntaxKind((tag >> 4) & 1023);
        let element = if tag < 0xc000 {
            let (token, rest) = text.split_at(n);
            text = rest;
            GreenToken::new(kind, token).into()
        } else {
            let children = stack.drain(stack.len() - n..).map(|id| table[id].clone());
            GreenNode::new(kind, children).into()
        };
        stack.push(table.len());
        table.push(element);
    }
    assert!(text.is_empty() && stack.len() == 1);
    table.pop().unwrap().into_node().unwrap()
}

#[test]
fn bundled_mark_trees_match_standard_parse() {
    use super::{Arc, HashSet, Prelude, ScriptModule, scan_header};
    let lib = Prelude::standard().unwrap();
    let mut checked = HashSet::new();
    for &(path, module) in ScriptModule::MODULES {
        if !checked.insert(module) {
            continue;
        }
        let text: Arc<str> = module.source().into();
        let file = super::super::checked_file(
            text.clone(),
            Arc::new(scan_header(text)),
            lib.syntax.clone(),
        )
        .unwrap();
        assert!(module.tree() == *file.green(), "{path}");
        let normal = super::super::surface::project(&file).unwrap();
        let cached = module.load(lib).unwrap();
        assert!(cached.root == normal.root.green().into_owned(), "{path}");
        assert_eq!(
            (
                cached.args,
                cached.float_rows,
                cached.hdf5,
                cached.read_stream,
                cached.math
            ),
            (
                normal.args,
                normal.float_rows,
                normal.hdf5,
                normal.read_stream,
                normal.math || normal.math_type
            ),
            "{path}"
        );
    }
    assert_eq!(checked.len(), lib.modules.scripts.len());
}

#[test]
fn custom_prelude_keeps_its_own_syntax_diagnostic() {
    use super::{Prelude, ScriptModule};
    let lib = Prelude::load("".into()).unwrap();
    let script = ScriptModule::Typeset;
    let expected = lib
        .surface(script.source().into())
        .err()
        .expect("missing operators");
    assert_eq!(script.load(&lib).err(), Some(expected));
}

#[test]
fn standard_modules_match_parsing_in_their_defining_environment() {
    use super::{Arc, Module, PRELUDE, Prelude, TESTING, imports, scan_header};
    let (prelude, testing) = bootstrap();
    let text: Arc<str> = PRELUDE.into();
    let header = Arc::new(scan_header(text.clone()));
    let plain = super::super::checked_file(text, header.clone(), Arc::default()).unwrap();
    assert!(prelude == *plain.green());
    let env = imports::environment(PRELUDE, &header, None).unwrap();
    let text: Arc<str> = TESTING.into();
    let plain =
        super::super::checked_file(text.clone(), Arc::new(scan_header(text)), Arc::new(env))
            .unwrap();
    assert!(testing == *plain.green());

    let standard = Prelude::standard().unwrap();
    let custom = Prelude::load(PRELUDE.into()).unwrap();
    for &module in Module::ALL {
        let text: Arc<str> = module.source().into();
        let raw = super::super::checked_file(
            text.clone(),
            Arc::new(scan_header(text)),
            standard.syntax.clone(),
        )
        .unwrap();
        assert!(module.tree() == *raw.green(), "module {}", module as usize);
        let expected = custom.bundled(module).unwrap();
        assert!(standard.bundled(module).unwrap().green() == expected.green());
    }
}
