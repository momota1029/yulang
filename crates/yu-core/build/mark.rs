//! Parse the standard libraries with the bundled prelude. Keep the
//! source for diagnostics and for callers that supply their own operators.
#[path = "../src/effect/nominal/syntax/prelude/packed/encode.rs"]
mod encode;
#[path = "../src/effect/nominal/syntax/prelude/imports.rs"]
mod imports;
use encode::Step;
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    fmt::Write,
    path::Path,
    sync::Arc,
};
use yu_syntax::{SyntaxEnvironment, SyntaxKind as K, SyntaxNode, parse_file, scan_header};

pub fn prepare(out: &Path, prelude: &str, native: bool) {
    const TESTING: &str = "../../lib/std/testing.yu";
    println!("cargo:rerun-if-changed={TESTING}");
    let testing = std::fs::read_to_string(TESTING).expect(TESTING);
    let header = scan_header(prelude.into());
    let companion = scan_header(testing.as_str().into());
    if native {
        pack(
            Some(out),
            "Prelude",
            "prelude.yu",
            prelude.into(),
            Arc::default(),
        );
        let prelude_env = imports::environment(prelude, &header, None).expect("prelude operators");
        pack(
            Some(out),
            "Testing",
            TESTING,
            testing.as_str().into(),
            Arc::new(prelude_env),
        );
    }
    let env = Arc::new(
        imports::environment(prelude, &header, Some((&testing, &companion)))
            .expect("standard operators"),
    );
    macro_rules! scripts {
        ($kind:ident; $($name:ident => $path:literal,)*) => {
            [$(($path, concat!(stringify!($kind), "-", stringify!($name)))),*]
        };
    }
    let mut methods = BTreeMap::<String, BTreeSet<&str>>::new();
    for (relative, name) in include!("mark_sources.rs")
        .into_iter()
        .chain(include!("module_sources.rs"))
    {
        let module = name.strip_prefix("Module-");
        if !native && module.is_none() {
            continue;
        }
        let path = format!("../../lib/std/{relative}");
        println!("cargo:rerun-if-changed={path}");
        let text: Arc<str> = std::fs::read_to_string(&path).expect(&path).into();
        let root = pack(native.then_some(out), name, &path, text, env.clone());
        if module == Some("Floats") {
            let checked = super::floats::compile(&root).unwrap_or_else(|| "&[]".into());
            std::fs::write(out.join("float_methods.rs"), checked).expect("standard float methods");
        }
        if module == Some("Int") {
            let checked = super::integers::compile(&root).unwrap_or_else(|| "&[]".into());
            std::fs::write(out.join("integer_functions.rs"), checked)
                .expect("standard integer functions");
        }
        if let Some(module) = module {
            // Driver::binding reads the direct Identifier of a
            // PatternFieldTail. Include private and nested declarations.
            for field in root
                .descendants()
                .filter(|n| n.kind() == K::PatternFieldTail)
            {
                for token in field
                    .children_with_tokens()
                    .filter_map(|e| e.into_token())
                    .filter(|t| t.kind() == K::Identifier)
                {
                    methods
                        .entry(token.text().to_owned())
                        .or_default()
                        .insert(module);
                }
            }
        }
    }
    let mut lookup = String::from("match name {\n");
    for (key, modules) in methods {
        write!(lookup, "{key:?} => &[").unwrap();
        for module in modules {
            write!(lookup, "Module::{module},").unwrap();
        }
        lookup.push_str("],\n");
    }
    lookup.push_str("_ => &[],\n}\n");
    std::fs::write(out.join("method_sources.rs"), lookup).expect("standard method names");
}

fn pack(
    out: Option<&Path>,
    name: &str,
    path: &str,
    text: Arc<str>,
    env: Arc<SyntaxEnvironment>,
) -> SyntaxNode {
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
    if let Some(out) = out {
        let mut image = Image::default();
        image.node(&root, &text);
        std::fs::write(
            out.join(format!("{name}.cst")),
            encode::encode(image.steps, image.seen.len()),
        )
        .expect(path);
    }
    root
}

// Intern exact immutable subtrees once at build time. Index by shallow
// keys so even a chain of nested expressions takes one visit per edge.
#[derive(Default)]
struct Image<'a> {
    steps: Vec<Step>,
    seen: HashMap<Part<'a>, u32>,
}

#[derive(PartialEq, Eq, Hash)]
enum Part<'a> {
    Token(u16, &'a str),
    Node(u16, Vec<u32>),
}

impl<'a> Image<'a> {
    fn node(&mut self, node: &SyntaxNode, source: &'a str) -> u32 {
        let mark = self.steps.len();
        let mut children = Vec::new();
        for child in node.children_with_tokens() {
            let id = if let Some(token) = child.as_token() {
                let text = &source[std::ops::Range::<usize>::from(token.text_range())];
                self.intern(self.steps.len(), Part::Token(token.kind() as u16, text))
            } else {
                self.node(child.as_node().unwrap(), source)
            };
            children.push(id);
        }
        self.intern(mark, Part::Node(node.kind() as u16, children))
    }

    fn intern(&mut self, mark: usize, part: Part<'a>) -> u32 {
        if let Some(&id) = self.seen.get(&part) {
            // All children of a repeated node were already defined before
            // its first use. Only references can have been emitted since mark.
            self.steps.truncate(mark);
            self.steps.push(Step::Reference(id));
            return id;
        }
        let step = match &part {
            Part::Token(kind, text) => {
                assert!(*kind < 1024);
                Step::Token(*kind, u32::try_from(text.len()).unwrap())
            }
            Part::Node(kind, children) => {
                assert!(*kind < 1024);
                Step::Node(*kind, u32::try_from(children.len()).unwrap())
            }
        };
        let id = u32::try_from(self.seen.len()).unwrap();
        self.seen.insert(part, id);
        self.steps.push(step);
        id
    }
}
