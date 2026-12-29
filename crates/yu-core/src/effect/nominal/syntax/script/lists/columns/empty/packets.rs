//! PacketLayouts.Replay.check_iff. Reconstruct the payload samples from
//! the live constructor recipes independently of the proposed row shape.
use super::*;
use std::{cell::RefCell, collections::BTreeSet, fmt::Write};

type Reports = BTreeSet<(String, Option<String>)>;

thread_local! {
    static REPORTS: RefCell<Option<Reports>> = const { RefCell::new(None) };
}

impl RowShape {
    pub(in super::super::super::super) fn packet_report(&self) -> Option<String> {
        Some(match self {
            RowShape::Leaf => ".leaf".into(),
            RowShape::Opt(x) => format!("(.unary .opt {})", x.packet_report()?),
            RowShape::List(x) => format!("(.unary .rows {})", x.packet_report()?),
            RowShape::Tuple(xs) if xs.len() == 2 => {
                format!(
                    "(.pair {} {})",
                    xs[0].packet_report()?,
                    xs[1].packet_report()?
                )
            }
            _ => return None,
        })
    }
}

fn sample(d: &Driver<'_>, v: &Data, site: &Node) -> Option<String> {
    Some(match v {
        Data::Scalar(..) | Data::Inferred(..) => ".scalar".into(),
        Data::Symbol(Tag::Enum(k), x) => {
            let [just, nil] = d.lib.option_tags()?;
            match x {
                Some(x) if *k == just => format!("(.unary .opt {})", sample(d, x, site)?),
                None if *k == nil => "(.unary .opt .hole)".into(),
                _ => return None,
            }
        }
        Data::Variant(..) => {
            let mut arms = d.choice_samples(v, site).ok()?.into_iter();
            let first = sample(d, &arms.next()?, site)?;
            arms.try_fold(first, |left, x| {
                Some(format!("(.choice {left} {})", sample(d, &x, site)?))
            })?
        }
        Data::Sequence(i) => {
            let child = if d.general_empty(*i) {
                ".hole"
            } else {
                ".scalar"
            };
            format!("(.unary .rows {child})")
        }
        Data::Tuple(xs) if xs.len() == 2 => format!(
            "(.pair {} {})",
            sample(d, &xs[0], site)?,
            sample(d, &xs[1], site)?
        ),
        _ => return None,
    })
}

pub(super) fn observe(d: &Driver<'_>, v: &Data, site: &Node, chosen: Option<&RowShape>) {
    REPORTS.with_borrow_mut(|reports| {
        let Some(reports) = reports else { return };
        let Some(s) = sample(d, v, site) else { return };
        if !s.contains(".choice ") {
            return;
        }
        let output = match chosen {
            None => None,
            Some(t) => Some(
                t.packet_report()
                    .expect("packet layout for a supported sample"),
            ),
        };
        reports.insert((s, output));
    });
}

#[test]
fn check_packet_layouts() {
    let prelude = Prelude::standard().unwrap();
    REPORTS.set(Some(Reports::default()));
    for expression in [
        "if i == 2: just i else: just (i,i)",
        "if i == 2: just (i,i) else: just i",
        "if i == 2: just [i] else: just i",
        "if i == 2: just (just i) else: just (just (i,i))",
        "(i, if i == 2: just i else: just (i,i))",
        "if i == 2: nil else: just (i,i)",
        "if i == 2: just i else: nil",
    ] {
        let src = format!("my a:list any=[]\n[2,3,2].fold a (\\a i -> a+[{expression}])");
        prelude
            .compile_script(src.clone().into())
            .unwrap_or_else(|e| panic!("{src}: {e:?}"));
    }
    let reports = REPORTS.take().unwrap();
    let mut text = String::from("import Yulang.PacketLayouts\nopen Yulang.PacketLayouts.Replay\n");
    let mut changed = [false; 2];
    for (s, result) in reports {
        let i = usize::from(result.is_some());
        let expected = result.map_or("none".to_string(), |x| format!("(some {x})"));
        writeln!(
            text,
            "example : check {s} {expected} = true := by decide +kernel"
        )
        .unwrap();
        if !std::mem::replace(&mut changed[i], true) {
            let wrong = if i == 0 { "(some .leaf)" } else { "none" };
            writeln!(
                text,
                "example : check {s} {wrong} = false := by decide +kernel"
            )
            .unwrap();
        }
    }
    assert_eq!(changed, [true, true], "{text}");
    if let Ok(path) = std::env::var("YULANG_PACKET_LAYOUTS") {
        std::fs::write(path, text).unwrap();
    }
}
