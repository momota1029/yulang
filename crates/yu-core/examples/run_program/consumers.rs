//! Compare reusable instances, including invalid tags and payloads, and
//! the list schemes with the open alphabet in lean/RunConsumers.lean.
use super::{Base, Exit, Outcome, Prelude, Value, io};
use serde::Deserialize;
use serde_json::{Value as Json, json};
use yu_core::{effect::nominal::Key, recursive::branch::Union};

#[derive(Deserialize)]
#[serde(untagged)]
enum Case {
    Consumer {
        source: String,
        owner: usize,
        owners: Vec<String>,
        cells: Option<usize>,
        rows: Vec<Row>,
    },
    List {
        source: String,
        argument: Vec<String>,
        lower: Vec<String>,
        center: usize,
        copies: bool,
        fixed: Vec<String>,
    },
}

#[derive(Deserialize)]
struct Row {
    inputs: Vec<[bool; 5]>,
    out: Option<(Option<usize>, Vec<[bool; 5]>)>,
    samples: Vec<(usize, Option<Value>, usize, Json)>,
}

const KINDS: [Base; 5] = [Base::Int, Base::Str, Base::Bool, Base::Rat, Base::Float];
fn bits(u: Union) -> [bool; 5] {
    KINDS.map(|k| u.contains(k))
}

fn mask(bs: [bool; 5]) -> Union {
    KINDS
        .into_iter()
        .zip(bs)
        .fold(Union::NEVER, |acc, (k, yes)| {
            if yes { acc.join(Union::atom(k)) } else { acc }
        })
}

pub(super) fn check(lib: &Prelude) {
    let (mut programs, mut rejected, mut calls, mut samples, mut lists) = (0, 0, 0, 0, 0);
    for line in io::stdin().lines() {
        let case: Case = serde_json::from_str(&line.unwrap()).unwrap();
        match case {
            Case::List {
                source,
                argument,
                lower,
                center,
                copies,
                fixed,
            } => {
                let f = lib.list_builder(source.as_str().into()).unwrap();
                assert_eq!(f.copies(), copies, "{source}");
                assert_eq!(f.fixed(), fixed, "{source}");
                let v = f.bind(7, &argument);
                assert_eq!(v.center(), center);
                assert_eq!(v.lower(), lower.iter().collect::<Vec<_>>(), "{source}");
                lists += 1;
            }
            Case::Consumer {
                source,
                owner,
                owners,
                cells,
                rows,
            } => {
                let c = lib.compile_consumer(source.as_str().into());
                let Some(n) = cells else {
                    assert!(c.is_err() && rows.is_empty(), "{source}");
                    rejected += 1;
                    continue;
                };
                let c = c.unwrap_or_else(|e| panic!("{source}: {e:?}"));
                // Compare the declared enum, independently of the number of
                // prelude enums allocated before a local declaration.
                assert_eq!(c.layout().name, owners[owner], "{source}");
                let model_owner = |id| {
                    let layout = c.image().layout(id).expect("result enum layout");
                    assert_eq!(layout.owner, id);
                    let slot = owners
                        .iter()
                        .position(|name| name == &layout.name)
                        .expect("result enum in the Lean catalog");
                    assert_eq!(slot == owner, id == c.layout().owner, "{source}");
                    slot
                };
                assert_eq!(c.projections(), n, "{source}");
                programs += 1;
                for row in rows {
                    let xs: Vec<_> = row.inputs.into_iter().map(mask).collect();
                    let bound = c.bind(&xs);
                    let actual = bound.as_ref().map(|f| match f.nominal() {
                        Some(v) => (
                            Some(model_owner(v.owner)),
                            v.columns.iter().copied().map(bits).collect(),
                        ),
                        None => (None, vec![bits(f.scalar().unwrap())]),
                    });
                    assert_eq!(actual, row.out, "{source} {xs:?}");
                    calls += 1;
                    for (tag, value, depth, expected) in row.samples {
                        let run = bound.as_ref().unwrap().run(
                            Key {
                                owner: c.layout().owner,
                                tag,
                            },
                            value,
                            depth,
                        );
                        let actual = match run {
                            None => Json::Null,
                            Some(Exit::Return(Outcome::Tagged { key, payload, .. })) => {
                                json!([model_owner(key.owner), key.tag, payload])
                            }
                            Some(exit) => super::comparison::outcome(exit),
                        };
                        assert_eq!(actual, expected, "{source} {xs:?} tag {tag} depth {depth}");
                        samples += 1;
                    }
                }
            }
        }
    }
    assert!(programs > 0 && rejected > 0 && calls > 0 && samples > 0 && lists > 0);
    println!(
        "{programs} consumers, {rejected} rejected, {calls} bindings, {samples} runs, {lists} list instances"
    );
}
