//! Check StoredReplay against three independent views. The syntax comes
//! from a fresh parse. The compiler emits slot identities *before* solving
//! and raw groups at generalization. The interpreter emits actual closures
//! (without inspecting stamps) and the independently constructed dispatch tree.
mod source;
use super::*;
use crate::effect::nominal::syntax::Prelude;
use std::cell::RefCell;

type Slots = Vec<Option<(Id, usize)>>;
pub(in super::super::super) type Opening = (usize, Slots);

#[derive(Clone, Debug)]
struct Sample {
    position: usize,
    projection: Option<String>,
    opened: Vec<Opening>,
    remaining: Slots,
    groups: Vec<Vec<usize>>,
    result: Option<Report>,
}

#[derive(Clone, Debug, Default)]
struct Report {
    locations: Vec<String>,
    entries: Vec<String>,
}

#[derive(Default)]
struct Trace {
    samples: Vec<Sample>,
    cuts: String,
}

thread_local! {
    static RECORDING: RefCell<Option<Trace>> = const { RefCell::new(None) };
}

pub(in super::super::super) fn audit(write: impl FnOnce(&mut String)) {
    RECORDING.with_borrow_mut(|log| {
        if let Some(t) = log {
            write(&mut t.cuts);
        }
    });
}

fn start(n: &Node) -> usize {
    n.text_range().start().into()
}

fn slots(g: &Graph, from: usize) -> Slots {
    g.elements[from..]
        .iter()
        .map(|(_, key, out)| Some((*out, key.as_ref()?.member.as_ref()?.range.start)))
        .collect()
}

pub(in super::super::super) fn opened(g: &mut Graph, site: Option<&Node>, first: usize) {
    if first < g.elements.len()
        && let Some(n) = site
        && RECORDING.with_borrow(Option::is_some)
    {
        g.openings.push((start(n), slots(g, first)));
    }
}

pub(super) fn prepared(item: &Node, name: Option<&str>, g: &Graph, groups: &[Vec<usize>]) {
    RECORDING.with_borrow_mut(|list| {
        if let Some(list) = list {
            list.samples.push(Sample {
                position: start(item),
                projection: name.map(str::to_owned),
                opened: g.openings.clone(),
                remaining: slots(g, 0),
                groups: groups.to_vec(),
                result: None,
            });
        }
    });
}

pub(super) fn observed(item: &Node, name: Option<&str>, value: &Data, tree: Option<&Tree>) {
    RECORDING.with_borrow_mut(|list| {
        if let Some(list) = list {
            let sample = list
                .samples
                .iter_mut()
                .find(|s| {
                    s.position == start(item)
                        && s.projection.as_deref() == name
                        && s.result.is_none()
                })
                .unwrap();
            let mut result = Report::default();
            result.locate(value, &mut vec![]);
            if let Some(tree) = tree {
                result.read(tree, &mut vec![], sample.groups.len());
            }
            result.entries.sort();
            result.locations.sort();
            sample.result = Some(result);
        }
    });
}

impl Report {
    fn locate(&mut self, value: &Data, path: &mut Vec<String>) {
        let mut closure = |n: &Node, lambda: bool, applied: usize| {
            self.locations.push(format!(
                "⟨[{}], {lambda}, {}, {applied}⟩",
                path.join(", "),
                start(n)
            ));
        };
        let local = match value {
            Data::Partial(p) => {
                closure(&p.target().body, false, p.next);
                &p.local
            }
            Data::Lambda(env, node, supplied) => {
                closure(node, true, *supplied);
                env.as_ref()
            }
            Data::Function(f) => return closure(&f.body, false, 0),
            Data::Restricted(_, x) => return self.locate(x, path),
            Data::Callback(c) => return self.locate(&c.callee, path),
            Data::Symbol(_, Some(x)) => {
                path.push(".payload".into());
                self.locate(x, path);
                path.pop();
                return;
            }
            Data::Record(_, fields) => {
                for (name, field) in fields.iter() {
                    path.push(format!(".field {name:?}"));
                    self.locate(field, path);
                    path.pop();
                }
                return;
            }
            Data::Tuple(_) | Data::List(_) => {
                let step = if matches!(value, Data::Tuple(_)) {
                    "tuple"
                } else {
                    "item"
                };
                for (i, x) in value.elements().iter().enumerate() {
                    path.push(format!(".{step} {i}"));
                    self.locate(x, path);
                    path.pop();
                }
                return;
            }
            Data::Inferred(..) | Data::Scalar(..) => return,
            _ => panic!(
                "unexpected stored shape: {:?}",
                std::mem::discriminant(value)
            ),
        };
        for (name, v) in local.names.iter() {
            path.push(format!(".captured {name:?}"));
            self.locate(v, path);
            path.pop();
        }
    }

    fn read(&mut self, tree: &Tree, path: &mut Vec<String>, count: usize) {
        let mut edge = |i, j| {
            self.entries
                .push(format!("⟨[{}], {i}, {j}⟩", path.join(", ")))
        };
        if tree.direct {
            assert!(tree.slots.is_empty());
            for i in 0..count {
                edge(i, i);
            }
        }
        for &(i, j) in &tree.slots {
            edge(i, j);
        }
        for (k, child) in &tree.children {
            path.push(match k {
                Field::Name(name) => format!(".name {name:?}"),
                Field::Index(i) => format!(".index {i}"),
            });
            self.read(child, path, count);
            path.pop();
        }
    }
}

const PRELUDE: &str = r#"role F 'a:
    type v
    our a.f: v
impl F int {type v=bool; our x.f=true}
impl F float {type v=int; our x.f=99}
impl F rat {type v=str; our x.f = "rat"}
my tag z=(z.f,z)
"#;

#[test]
fn check_stored_dispatch() {
    let prelude = Prelude::standard().unwrap();
    let mut proof =
        String::from("import Yulang.StoredReplay\nopen Yulang.UnifiedInference.StoredReplay\n");
    let mut trial = |definition: &str, emit: &str, want: &str| {
        let source: Arc<str> = format!("{PRELUDE}{definition}\n{emit}\nread ()").into();
        RECORDING.set(Some(Trace::default()));
        let script = prelude.compile_script(source.clone()).unwrap();
        let trace = RECORDING.take().unwrap();
        proof.push_str(&trace.cuts);
        source::record(&prelude.parse(source).unwrap(), &trace.samples, &mut proof);
        assert_eq!(script.schemes().len(), 1, "{definition}");
        assert_eq!(
            script.run(&mut Vec::new(), 64).unwrap(),
            [want],
            "{definition}"
        );
    };
    for (definition, call) in [
        ("my h={first:tag,}", "h.first x"),
        ("my h=(tag,1)", "h.0 x"),
        ("my h=(tag,tag)", "h.0 x"),
        ("my h=(tag,tag)\nmy pass h=h", "(pass h).0 x"),
        ("my q=tag\nmy h=(q,1)", "h.0 x"),
        ("my h={inside:(1,tag),}", "h.inside.1 x"),
        (
            "my h=[tag,tag]",
            "(case h:[g,..] -> g x, [] -> builtin::abort \"empty\")",
        ),
        ("my (g,_)=(tag,1)", "g x"),
        ("my t={g:tag,}\nmy {g}=t", "g x"),
        ("my (_,g)=(1,\\z -> tag z)", "g x"),
        (
            "enum wrap 'a = make 'a\nmy h=wrap::make tag",
            "(case h:wrap::make g -> g x)",
        ),
        (
            "my h=just (\\z -> tag z)",
            "(case h:just g -> g x, nil -> builtin::abort \"empty\")",
        ),
        (
            "my h=[tag]",
            "(case h:[g,..] -> g x, [] -> builtin::abort \"empty\")",
        ),
        ("my ap f y=f y\nmy h=ap tag", "h x"),
        ("my ap=\\g z -> g z\nmy h=ap tag", "h x"),
        ("my ap=\\g z -> g z\nmy h=ap (\\z -> tag z)", "h x"),
        ("my h={first:\\z -> tag z,}", "h.first x"),
        ("my b={first:tag,}\nmy h=b", "h.first x"),
        ("my ap f y=f y\nmy q=ap tag\nmy h={first:q,}", "h.first x"),
    ] {
        trial(
            definition,
            &format!("my p x=({call},(if true:x else:1.0).f,x)\nour read ()=p 1"),
            "((99, 1), 99, 1)",
        );
    }
    for definition in [
        "my (g,k)=(tag,tag)",
        "my h=(tag,tag)\nmy (g,k)=h",
        "my {g,k}={k:tag,g:tag}",
        "my ap f x=f x\nmy (g,k)=(ap tag,tag)",
        "my ap f x=f x\nmy {g,k}={k:ap(tag),g:ap tag}",
        "my (g,k)=(\\x -> tag x,tag)",
        "my (g,k)=(tag,\\x -> tag x)",
        "my (g,k)=(\\x -> tag x,\\y -> tag y)",
    ] {
        trial(
            definition,
            "my p x y=(g x,k y,(if true:x else:1.0).f,(if true:y else:1 / 2).f)\nour read ()=p 1 1",
            r#"((99, 1), ("rat", 1), 99, "rat")"#,
        );
    }
    trial(
        "my pair x y=(tag x,tag y,x,y)\nmy h=pair 1",
        "my p x=(h x,(if true:x else:1.0).f,x)\nour read ()=p 1",
        "(((true, 1), (99, 1), 1, 1), 99, 1)",
    );
    trial(
        "my apply=\\f g a b -> (f a,g b)\nmy first=apply tag\nmy second=first tag",
        "my p x=(second 1 x,(if true:x else:1.0).f)\nour read ()=p 1",
        "(((true, 1), (99, 1)), 99)",
    );
    trial(
        "my h=(tag,tag)",
        "my p x y=(h.0 x,h.1 y,(if true:x else:1.0).f,(if true:y else:1 / 2).f)\nour read ()=p 1 1",
        r#"((99, 1), ("rat", 1), 99, "rat")"#,
    );
    trial(
        "my h={left:tag,right:tag}",
        "my p x y=(h.left x,h.right y,(if true:x else:1.0).f,(if true:y else:1 / 2).f)\nour read ()=p 1 1",
        r#"((99, 1), ("rat", 1), 99, "rat")"#,
    );
    trial(
        r"my h=(tag,\x -> (x.f,x))",
        "my p x y=(h.0 x,h.1 y,(if true:x else:1.0).f,(if true:y else:1 / 2).f)\nour read ()=p 1 1",
        r#"((99, 1), ("rat", 1), 99, "rat")"#,
    );
    for (call, decision) in [
        ("pass h", ".many"),
        ("ignore_pair h", ".none"),
        ("((pass h).0 1,[1])", ".blocked"),
    ] {
        let source = format!(
            "{PRELUDE}my h=(tag,tag)\nmy pass h=h\nmy ignore_pair y=1\nour read ()={call}\nread ()"
        );
        RECORDING.set(Some(Trace::default()));
        let _script = prelude.compile_script(source.into()).unwrap();
        let trace = RECORDING.take().unwrap();
        assert!(
            trace.cuts.contains(&format!("{decision} = true")),
            "{call} {decision}"
        );
        proof.push_str(&trace.cuts);
    }
    let associated = r#"act ask:
    our get: () -> int
act log:
    our get: () -> int
role F 'a:
    type v
    type e
    our a.f: [e] v
impl F int {type v=int; type e=[ask]; our x.f=ask::get()}
impl F float {type v=int; type e=[]; our x.f=99}
impl F rat {type v=int; type e=[log]; our x.f=log::get()}
my tag z=(z.f,z)
my h=(tag,tag)
my p x y=(h.0 x,h.1 y,(if true:x else:1.0).f,(if true:y else:1 / 2).f)
our read ()=p 1 1
my run (x: [log] _) = catch x:
    log::get(), k -> run(k 73)
    v -> v
run(read())"#;
    RECORDING.set(Some(Trace::default()));
    let script = prelude.compile_script(associated.into()).unwrap();
    let trace = RECORDING.take().unwrap();
    assert!(trace.cuts.contains("Projection.replay"));
    proof.push_str(&trace.cuts);
    source::record(
        &prelude.parse(associated.into()).unwrap(),
        &trace.samples,
        &mut proof,
    );
    assert_eq!(
        script.run(&mut Vec::new(), 64).unwrap(),
        ["((99, 1), (73, 1), 99, 73)"]
    );
    let indirect = associated
        .replace("my h=(tag,tag)", "my h=(tag,tag)\nmy pass h=h")
        .replace("h.0 x,h.1 y", "(pass h).0 x,(pass h).1 y");
    RECORDING.set(Some(Trace::default()));
    let script = prelude.compile_script(indirect.into()).unwrap();
    let trace = RECORDING.take().unwrap();
    assert!(trace.cuts.contains("Projection.diagonal"));
    proof.push_str(&trace.cuts);
    assert_eq!(
        script.run(&mut Vec::new(), 64).unwrap(),
        ["((99, 1), (73, 1), 99, 73)"]
    );
    for label in [
        "checkCut",
        "Projection.replay",
        "missing request",
        "source parameter",
        "moved a method occurrence",
        "different hidden dictionary scope",
        "Projection.diagonal",
        "missing tree edge",
        "incorrect component count",
        "old slot",
        "misplaced payload",
    ] {
        assert!(proof.contains(label), "missing {label} check");
    }
    if let Some(path) = std::env::var_os("YULANG_STORED_REPORT") {
        std::fs::write(path, proof).unwrap();
    }
}

#[test]
fn check_stored_dispatch_guards() {
    let prelude = Prelude::standard().unwrap();
    for (definition, call) in [
        // Different roles can have unrelated dictionaries.
        (
            "role Other 'a:\n    type v\n    our a.other: v\nmy z x=(x.other,x)\nmy h=(tag,z)",
            "h.0 1",
        ),
        // Both fields are visible. No immediate projection.
        ("my h=(tag,tag)\nmy pass h=h", "pass h"),
    ] {
        let source = format!("{PRELUDE}{definition}\nour read ()={call}\nread ()");
        RECORDING.set(Some(Trace::default()));
        let _script = prelude.compile_script(source.into()).unwrap();
        let trace = RECORDING.take().unwrap();
        assert!(
            trace
                .samples
                .iter()
                .any(|sample| sample.remaining.len() >= 2),
            "{definition}"
        );
        assert!(!trace.cuts.contains("Projection.replay"), "{definition}");
    }
}
