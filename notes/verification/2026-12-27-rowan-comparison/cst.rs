//! Emit the complete event stream, token spellings and diagnostics for cmp.
#[path = "../../../crates/yu-core/src/effect/nominal/syntax/prelude/imports.rs"]
mod imports;
use std::{
    fs,
    io::{self, Write},
    sync::Arc,
};
use yu_syntax::{SyntaxNode, WalkEvent, parse_file, scan_header};

fn main() {
    let lib = fs::read_to_string("lib/std/prelude.yu").unwrap();
    let testing = fs::read_to_string("lib/std/testing.yu").unwrap();
    let env = Arc::new(
        imports::environment(
            &lib,
            &scan_header(lib.as_str().into()),
            Some((&testing, &scan_header(testing.as_str().into()))),
        )
        .unwrap(),
    );
    let mut out = io::BufWriter::new(io::stdout().lock());
    let mut inputs = vec![lib, testing];
    for path in [
        "examples/yumark_graphics/main.yu",
        "examples/yumark_paths/main.yu",
        "lib/std/yumark/typeset.yu",
        "lib/std/stats/methods.yu",
    ] {
        inputs.push(fs::read_to_string(path).unwrap());
    }
    for s in [
        "",
        " \n",
        "my 名前 = ",
        "my café x = (x, \n",
        "our f x = 1\nsay (f 1)",
        "my z = [β, 2",
        "my f = if a: b\nelse:",
        "say \"終端",
        "our f a = (a + 1)\nour g b = f b\nsay (g 2)",
    ] {
        // All UTF-8 character boundaries, including incomplete constructs.
        inputs.extend(s.char_indices().map(|(i, _)| s[..i].to_owned()));
        inputs.push(s.to_owned());
    }
    let mut recovered = 0;
    let mut diagnostics = 0;
    let mut events = 0;
    for (index, s) in inputs.iter().enumerate() {
        let text: Arc<str> = s.as_str().into();
        let parsed = parse_file(text.clone(), Arc::new(scan_header(text)), env.clone());
        let root = SyntaxNode::new_root(parsed.green().clone());
        assert_eq!(root.to_string(), *s);
        let errors = parsed.syntax_diagnostics().unwrap();
        let recoveries = parsed.try_structural_recoveries().unwrap();
        diagnostics += errors.len();
        recovered += recoveries.len();
        writeln!(out, "{index} {errors:?} {recoveries:?}").unwrap();
        let mut nodes = root.descendants();
        let mut path = Vec::new();
        for event in root.preorder_with_tokens() {
            let (tag, part) = match event {
                WalkEvent::Enter(x) => ('+', x),
                WalkEvent::Leave(x) => ('-', x),
            };
            if tag == '-'
                && let Some(node) = part.as_node()
            {
                assert_eq!(path.pop().as_ref(), Some(node));
            }
            assert_eq!(part.parent().as_ref(), path.last());
            if tag == '+'
                && let Some(node) = part.as_node()
            {
                assert_eq!(nodes.next().as_ref(), Some(node));
                path.push(node.clone());
            }
            let token = part.as_token().map(|t| t.text());
            writeln!(
                out,
                "{tag} {:?} {:?} {} {token:?}",
                part.kind(),
                part.text_range(),
                part.index()
            )
            .unwrap();
            events += 1;
        }
        assert!(nodes.next().is_none() && path.is_empty());
    }
    assert!(diagnostics > 0 && recovered > 0);
    eprintln!(
        "inputs={} events={events} diagnostics={diagnostics} recoveries={recovered}",
        inputs.len()
    );
}
