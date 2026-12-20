// Only consumes the matching, build-generated tree in this binary. No file
// lookup, platform-dependent layout or pointers from the build host.
pub(super) fn restore(mut text: &str, image: &[u8]) -> rowan::GreenNode {
    use rowan::{GreenNodeBuilder, SyntaxKind};
    let mut builder = GreenNodeBuilder::new();
    let mut words = image
        .chunks_exact(2)
        .map(|w| u16::from_le_bytes([w[0], w[1]]));
    while let Some(tag) = words.next() {
        match tag {
            u16::MAX => builder.finish_node(),
            kind if kind & 0x8000 != 0 => builder.start_node(SyntaxKind(kind & 0x7fff)),
            token => {
                let kind = token >> 5;
                let len = match token & 31 {
                    31 => {
                        usize::from(words.next().unwrap())
                            | (usize::from(words.next().unwrap()) << 16)
                    }
                    short => usize::from(short),
                };
                let (token, rest) = text.split_at(len);
                builder.token(SyntaxKind(kind), token);
                text = rest;
            }
        }
    }
    assert!(text.is_empty());
    builder.finish()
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
            (cached.args, cached.float_rows, cached.math),
            (
                normal.args,
                normal.float_rows,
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
