//! Check the two ends of a generalized append independently of the
//! implementation's traversal. In these scripts 0 is xs and 1 and 2
//! are records with a distinguished k, supplied by x or y. The m field
//! is unchanged. SequenceBounds.wrap_iff justifies comparing k.
use super::*;
use std::fmt::Write;

type Ends = (Vec<usize>, Vec<usize>);

thread_local! {
    static ACTIVE: RefCell<Option<(String, Vec<Ends>)>> = const { RefCell::new(None) };
}

pub(super) fn recording() -> bool {
    ACTIVE.with_borrow(Option::is_some)
}

pub(super) fn record(f: &Definition, scheme: &Scheme) {
    ACTIVE.with_borrow_mut(|slot| {
        let Some((source, reports)) = slot else {
            return;
        };
        if f.body.ancestors().last().unwrap().text() == source.as_str() {
            reports.push(reopen(scheme));
        }
    });
}

fn reopen(scheme: &Scheme) -> Ends {
    // Observe an actual fresh application, before its caller constrains
    // the arguments. Skip the leading bool used to select a branch.
    let mut g = Graph::default();
    let mut result = scheme.instantiate(&mut g);
    let mut args = Vec::new();
    while let Some(arrow) = g.arrow_at(result) {
        args.push(arrow.input);
        result = arrow.output;
    }
    let [_, xs, _, _] = args.as_slice() else {
        panic!("expected b, xs, x, y")
    };
    let center = g.list_center(*xs).unwrap();
    if let Some(out) = g.list_center(result) {
        assert!(g.list_sites[&result]);
        assert_eq!(center, out);
    }
    let mut lo = Vec::new();
    let mut hi = Vec::new();
    for (label, id) in args.iter().skip(1).enumerate() {
        if g.list_center(*id) == Some(center) && !g.list_sites[id] {
            lo.push(label);
            hi.push(label);
        }
    }
    // Each constructed row contributes its actual k sources to the
    // lower endpoint. The case with two records may share one k port.
    for &(row, to) in &g.pending {
        if to != center {
            continue;
        }
        let Some(fields) = g.products.get(&row) else {
            continue;
        };
        assert!(g.provided.contains(&row));
        assert_eq!(fields.len(), 2);
        let key = fields[&Field::Name("k".into())];
        let m = fields[&Field::Name("m".into())];
        assert_eq!(g.ports[m].lower, Bound::scalar(Base::Int));
        for &(from, dest) in &g.pending {
            if dest == key {
                lo.push(
                    args.iter()
                        .skip(1)
                        .position(|p| *p == from)
                        .expect("unknown k source"),
                );
            }
        }
    }
    (lo, hi)
}

#[test]
fn check_sequence_schemes() {
    let p = Prelude::standard().unwrap();
    let mut text = String::from("import Yulang.SequenceScheme\nopen Yulang.SequenceScheme\n");
    let mut count = 0;
    for (body, term) in [
        ("xs+[{k:x,m:0}]", ".join (.arg 0) (.fresh [1])"),
        ("[{k:x,m:0}]+xs", ".join (.fresh [1]) (.arg 0)"),
        ("if b: xs else: [{k:x,m:0}]", ".join (.arg 0) (.fresh [1])"),
        (
            "xs+[{k:x,m:0}]+xs",
            ".join (.join (.arg 0) (.fresh [1])) (.arg 0)",
        ),
        (
            "xs+[{k:x,m:0}]+[{k:y,m:0}]",
            ".join (.join (.arg 0) (.fresh [1])) (.fresh [2])",
        ),
        ("xs+[{k:x,m:0},{k:y,m:0}]", ".join (.arg 0) (.fresh [1,2])"),
        (
            "xs+[if b: ({k:x,m:0}) else: ({k:y,m:0})]",
            ".join (.arg 0) (.fresh [1,2])",
        ),
        (
            "\n    my ignored=xs+[{k:x,m:0}]\n    7",
            ".join (.arg 0) (.fresh [1])",
        ),
    ] {
        let src = format!("pub f(b:bool) xs x y={body}\n0\n");
        ACTIVE.set(Some((src.clone(), Vec::new())));
        p.inspect_script(src.into()).unwrap();
        let (_, reports) = ACTIVE.take().unwrap();
        assert!(!reports.is_empty(), "{body}");
        for (lo, hi) in reports {
            writeln!(
                text,
                "def e{count} : Body := {term}
def s{count} : Scheme := ⟨{lo:?},{hi:?}⟩
example : check e{count} s{count} = true := by decide +kernel"
            )
            .unwrap();
            count += 1;
        }
    }
    let Ok(path) = std::env::var("YULANG_SEQUENCE_SCHEMES") else {
        return;
    };
    text.push_str(
        "example : check e0 ⟨[0],[0]⟩ = false := by decide +kernel
example : check e0 ⟨[1],[0]⟩ = false := by decide +kernel
example : check e0 { s0 with hi := [] } = false := by decide +kernel
example : check e0 { s0 with hi := [0,1] } = false := by decide +kernel
example : check e0 { s0 with lo := [0,1,2] } = false := by decide +kernel\n",
    );
    std::fs::write(path, text).unwrap();
}
