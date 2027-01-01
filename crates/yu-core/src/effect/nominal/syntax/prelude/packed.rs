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

// Only for compiler-generated images. A realm must verify its tree locally
// and authenticate the source, build and bytes before reaching this decoder.
pub(in super::super) fn restore(mut text: &str, image: &[u8]) -> rowan::GreenNode {
    use rowan::{GreenNode, GreenToken, NodeOrToken, SyntaxKind};
    // Only elements referenced again have an index. Every definition
    // leaves its original element on the stack for the enclosing node.
    let count = u32::from_le_bytes(image[..4].try_into().unwrap()) as usize;
    let depth = u32::from_le_bytes(image[4..8].try_into().unwrap()) as usize;
    let mut table: Vec<NodeOrToken<GreenNode, GreenToken>> = Vec::with_capacity(count);
    let mut stack = Vec::with_capacity(depth);
    let mut words = image[8..].chunks_exact(2);
    while let Some((tag, n)) = instruction(&mut words) {
        if tag < 0x8000 {
            text = &text[usize::from(table[n].text_len())..];
            stack.push(table[n].clone());
            continue;
        }
        let kind = SyntaxKind((tag >> 4) & 1023);
        let element: NodeOrToken<GreenNode, GreenToken> = if tag < 0xc000 {
            let (token, rest) = text.split_at(n);
            text = rest;
            GreenToken::new(kind, token).into()
        } else {
            GreenNode::new(kind, stack.drain(stack.len() - n..)).into()
        };
        if tag & 8 != 0 {
            table.push(element.clone());
        }
        stack.push(element);
    }
    assert!(text.is_empty() && stack.len() == 1 && table.len() == count);
    stack.pop().unwrap().into_node().unwrap()
}

fn instruction(words: &mut std::slice::ChunksExact<'_, u8>) -> Option<(u16, usize)> {
    let mut word = || words.next().map(|w| u16::from_le_bytes([w[0], w[1]]));
    let tag = word()?;
    let mask = if tag < 0x8000 { 0x7fff } else { 7 };
    let mut n = usize::from(tag & mask);
    if tag & mask == mask {
        n = usize::from(word()?);
        if n == 0xffff {
            n = usize::from(word()?) | (usize::from(word()?) << 16);
        }
    }
    Some((tag, n))
}

mod verify;
pub(in super::super) use verify::verify;
mod encode;
pub(in super::super) use encode::tree;

#[test]
fn private_definitions_do_not_shift_shared_children_or_byte_boundaries() {
    use encode::Step::{Node, Reference, Token};
    for bytes in [6, 7, 65_534, 65_535, 65_536] {
        let payload = "a".repeat(bytes);
        let text = format!("あ{payload}！{payload}");
        let image = encode::encode(
            vec![
                Token(0, 3),
                Token(1, bytes as u32),
                Node(1023, 1),
                Token(2, 3),
                Reference(2),
                Node(3, 4),
            ],
            5,
        );
        assert_eq!(u32::from_le_bytes(image[..4].try_into().unwrap()), 1);
        let root = restore(&text, &image);
        assert_eq!(root.to_string(), text);
        let mut nodes = root.children().filter_map(rowan::NodeOrToken::into_node);
        let first = nodes.next().unwrap();
        assert_eq!(first.kind(), rowan::SyntaxKind(1023));
        assert!(std::ptr::eq(first, nodes.next().unwrap()));
    }
}

#[test]
fn wide_shared_indices_and_child_counts_are_lossless() {
    use encode::Step::{Node, Reference, Token};
    // The first reference and the root each cross both escape widths.
    let count = 65_537;
    let mut tape: Vec<_> = (0..count).map(|i| Token((i % 1024) as u16, 1)).collect();
    tape.extend((0..count).rev().map(Reference));
    tape.push(Node(0, count * 2));
    let image = encode::encode(tape, count as usize + 1);
    let text = "a".repeat(2 * count as usize);
    let root = restore(&text, &image);
    let children: Vec<_> = root.children().map(|v| v.into_token().unwrap()).collect();
    for (i, child) in children.iter().take(count as usize).enumerate() {
        assert!(std::ptr::eq(*child, children[children.len() - 1 - i]));
    }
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
