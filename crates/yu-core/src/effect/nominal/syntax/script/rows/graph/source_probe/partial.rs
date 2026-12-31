//! SequencePartial.check_iff. Read the bounds on each remaining
//! argument as the actual stored closure opens, before adding the
//! call's constraints. Here 0 is the fixed sequence and 1, 2 the two
//! fresh suppliers. The observed component is the int under just.
use super::*;
use std::fmt::Write;

#[derive(Default, Debug, Eq, PartialEq)]
struct Residual {
    lo: Vec<usize>,
    hi: Vec<usize>,
}

struct Sample {
    first: usize,
    reports: Vec<Residual>,
}

thread_local! {
    static ACTIVE: RefCell<Option<Sample>> = const { RefCell::new(None) };
}

pub(in super::super::super) fn opened(g: &Graph, site: Option<&Node>, root: CallTarget) {
    ACTIVE.with_borrow_mut(|slot| {
        let Some(sample) = slot else { return };
        if !site.is_some_and(|s| s.text() == "apply_later") {
            return;
        }
        let mut current = root;
        let mut r = Residual::default();
        for label in sample.first..=2 {
            let arrow = current.arrow(g).expect("remaining parameter");
            let input = arrow.input;
            assert_eq!(g.enum_sites.get(&input), Some(&false));
            let payload = g.option_payload(input).expect("opt input");
            let p = &g.ports[payload];
            let int = Bound::scalar(Base::Int);
            // Only an upper bound on the fresh argument corresponds
            // to its value being below the fixed element.
            if let Some(bound) = p.upper {
                assert_eq!(bound, int);
                r.lo.push(label);
            }
            if p.lower != Bound::NEVER {
                assert_eq!(p.lower, int);
                r.hi.push(label);
            }
            current = arrow.output.into();
        }
        assert!(current.arrow(g).is_none());
        sample.reports.push(r);
    });
}

#[test]
fn check_partial_sequences() {
    let p = Prelude::standard().unwrap();
    let mut text = String::from(
        "import Yulang.SequencePartial\nopen Yulang.SequencePartial\ndef e := Yulang.SequenceScheme.Body.join (.arg 0) (.fresh [1,2])\n",
    );
    let mut count = 0;
    for (ty, seed, body) in [
        ("(opt int)", "just 1", "a+[x,y]"),
        ("(opt int)", "just 1", "a+[x]+[y]"),
        ("(opt int)", "just 1", "\n    my ignored=a+[x,y]\n    7"),
        (
            "{k:opt int,m:int}",
            "{k:just 1,m:1}",
            "a+[{k:x,m:1},{k:y,m:1}]",
        ),
    ] {
        for (first, prefix, args) in [
            (1, "my apply_later=f false a", "(just 4) (just 5)"),
            (1, "my g=f false\nmy apply_later=g a", "(just 4) (just 5)"),
            (2, "my g=f false a\nmy apply_later=g (just 4)", "(just 5)"),
        ] {
            let src = format!(
                "pub f (b:bool) a x y={body}\nmy a:list {ty}=[{seed}]\n{prefix}\napply_later {args}\n"
            );
            ACTIVE.set(Some(Sample {
                first,
                reports: Vec::new(),
            }));
            p.inspect_script(src.clone().into()).unwrap();
            let sample = ACTIVE.take().unwrap();
            assert!(!sample.reports.is_empty(), "{src}");
            for r in sample.reports {
                assert_eq!(r.lo, (first..=2).collect::<Vec<_>>(), "{src}");
                assert!(r.hi.is_empty(), "{src}");
                writeln!(text,"example : check e (fun i => i < {first}) ⟨{:?},{:?}⟩ = true := by decide +kernel", r.lo,r.hi).unwrap();
                count += 1;
            }
        }
    }
    assert!(count >= 12);
    if let Ok(path) = std::env::var("YULANG_PARTIAL_SEQUENCES") {
        text.push_str(
            "example : check e (fun i => i < 1) ⟨[1],[]⟩ = false := by decide +kernel
example : check e (fun i => i < 1) ⟨[2],[]⟩ = false := by decide +kernel
example : check e (fun i => i < 2) ⟨[1,2],[]⟩ = false := by decide +kernel
example : check e (fun i => i < 2) ⟨[2],[2]⟩ = false := by decide +kernel
",
        );
        std::fs::write(path, text).unwrap();
    }
}
