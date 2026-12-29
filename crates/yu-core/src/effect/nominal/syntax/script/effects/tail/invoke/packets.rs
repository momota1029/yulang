//! RecursivePackets.Replay.check_iff. Read the tags at the item stores
//! made while packing a return, then independently read the decoder after
//! opening the one-slot result. At this boundary branch choices are already
//! merged. Order and multiplicity of recursive runs do not affect coverage.
use super::*;
use crate::recursive::branch::handlers::Closing;
use std::{cell::RefCell, fmt::Write};

#[derive(Debug)]
struct Report {
    calls: usize,
    stores: Vec<Vec<usize>>,
    decoder: Vec<usize>,
}

thread_local! {
    static REPORTS: RefCell<Option<Vec<Report>>> = const { RefCell::new(None) };
}

fn tags(d: &Driver<'_>, i: usize) -> Vec<usize> {
    d.effects.closures[&d.effects.origin(i)]
        .iter()
        .flat_map(|arm| std::iter::once(arm.tag).chain(arm.other.iter().copied()))
        .collect()
}

pub(super) fn observe(d: &Driver<'_>, (start, calls): (usize, usize), value: &Data) {
    REPORTS.with_borrow_mut(|reports| {
        let Some(reports) = reports else { return };
        let Data::Segments(parts) = value else { return };
        let [
            lists::Segment {
                source: lists::Run::Items(slot),
                ..
            },
        ] = parts.as_ref()
        else {
            panic!("one immutable array per recursive return");
        };
        let mut array = None;
        let mut stores = Vec::new();
        for step in &d.steps[start..] {
            let Step::Handler(op) = step else { continue };
            match op.as_ref() {
                Control::Closing(Closing::EmptyItems { to }) if array.is_none() => {
                    array = Some(*to)
                }
                Control::Closing(Closing::StoreItem {
                    array: dst, from, ..
                }) if array == Some(*dst) => {
                    stores.push(tags(d, *from));
                }
                _ => {}
            }
        }
        reports.push(Report {
            calls,
            stores,
            decoder: tags(d, *slot),
        });
    });
}

#[test]
fn check_recursive_packets() {
    let prelude = Prelude::standard().unwrap();
    let mut text =
        String::from("import Yulang.RecursivePackets\nopen Yulang.RecursivePackets.Replay\n");
    let mut altered = false;
    for expr in [
        "walk (n-1) + [(n,n)]",
        "[just (n,n)] + walk (n-1)",
        "walk (n-1) + [[n]] + walk (n-1)",
        "walk (n-1) + [if n == 1: n else: (n,n)]",
        "[(n,[n])] + walk (n-1) + [false]",
    ] {
        let src = format!("my walk (n:int): list any = if n == 0: [] else: {expr}\nwalk 2");
        REPORTS.set(Some(Vec::new()));
        prelude
            .compile_script(src.clone().into())
            .unwrap_or_else(|e| panic!("{src}: {e:?}"));
        let reports = REPORTS.take().unwrap();
        assert!(!reports.is_empty(), "{src}");
        for Report {
            calls,
            stores,
            decoder,
        } in reports
        {
            assert_eq!(calls, expr.matches("walk").count(), "{src}");
            let mut body = String::from(".empty");
            for _ in 0..calls {
                body = format!("(.append {body} .call)");
            }
            for store in stores {
                let mut choice = String::from(".empty");
                for id in store {
                    choice = format!("(.choose {choice} (.emit {id}))");
                }
                body = format!("(.append {body} {choice})");
            }
            assert!(!decoder.is_empty(), "{src}");
            writeln!(
                text,
                "example : check {body} {decoder:?} = true := by decide +kernel"
            )
            .unwrap();
            if !altered {
                let extra = decoder.iter().max().unwrap() + 1;
                writeln!(
                    text,
                    "example : check {body} [] = false := by decide +kernel"
                )
                .unwrap();
                writeln!(
                    text,
                    "example : check {body} ({extra} :: {decoder:?}) = false := by decide +kernel"
                )
                .unwrap();
                altered = true;
            }
        }
    }
    if let Ok(path) = std::env::var("YULANG_RECURSIVE_PACKETS") {
        std::fs::write(path, text).unwrap();
    }
}
