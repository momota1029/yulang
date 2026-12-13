//! Compare each whole-file list image and result with RunLists.lean.
use super::{Exit, Prelude, io};
use serde::Deserialize;
use serde_json::{Value as Json, json};
use yu_core::interval::list::program::{Argument, Atom, Image, Library};

#[derive(Deserialize)]
struct Case {
    source: String,
    out: Json,
}

fn repr(v: &Atom) -> String {
    match v {
        Atom::Num(n) => n.to_string(),
        Atom::Bit(b) => b.to_string(),
        Atom::Float(n) => n.to_string(),
        Atom::Rat(q) => q.to_string(),
        Atom::Text(s) => s.to_string(),
    }
}

fn row(image: &Image) -> Json {
    let mut code = Vec::new();
    for p in image.code() {
        let arg = match &p.parameter {
            Argument::Union(ts) => {
                let mut types = ts.clone();
                types.sort_unstable();
                json!(types)
            }
            Argument::Expected(t) => json!(t),
        };
        let mut items = Vec::new();
        for i in &p.items {
            let name = match i.value.as_ref() {
                Atom::Num(_) => "int",
                Atom::Bit(_) => "bool",
                Atom::Float(_) => "float",
                Atom::Rat(_) => "rat",
                Atom::Text(_) => "str",
            };
            items.push(json!([name, repr(&i.value), i.converts()]));
        }
        code.push(json!([arg, items]));
    }
    let out = match image.run() {
        Exit::Return(vs) => json!(vs.iter().map(repr).collect::<Vec<_>>()),
        Exit::Abort(m) => json!(m),
    };
    json!([image.result(), code, out])
}

pub(super) fn check(prelude: &Prelude) {
    let mut lib = Library::default();
    assert!(lib.link("int", "user_id", |v| Exit::Return(Atom::Text(
        format!("id {}", repr(&v)).into()
    ))));
    assert!(lib.link("int", "reject", |v| Exit::Abort(
        format!("bad {}", repr(&v)).into()
    )));
    let (mut passed, mut rejected, mut aborted) = (0, 0, 0);
    for line in io::stdin().lines() {
        let Case { source, out } = serde_json::from_str(&line.unwrap()).unwrap();
        let got = match prelude.compile_lists(source.as_str().into(), &lib) {
            Ok(image) => {
                let value = row(&image);
                passed += 1;
                if value[2].is_string() {
                    aborted += 1;
                }
                value
            }
            Err(e) => {
                assert!(out.is_null(), "{source} was rejected: {e:?}");
                rejected += 1;
                Json::Null
            }
        };
        assert_eq!(got, out, "{source}");
    }
    assert!(passed > 0 && rejected > 0 && aborted > 0);
    println!("{passed} list images ({aborted} aborts), {rejected} rejections");
}
