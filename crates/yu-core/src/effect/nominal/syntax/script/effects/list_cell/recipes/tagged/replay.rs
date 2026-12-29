//! Read tags and payload layouts from the writer and its allocated
//! slots separately. A changed path, owner, tag or final slot must
//! fail even when it would occupy the same number of registers.
use super::*;
use std::{cell::RefCell, collections::BTreeSet, fmt::Write};

type Path = Vec<(usize, usize)>;
type Shape = (Path, Option<usize>);
#[derive(Default)]
struct Reports {
    layouts: Vec<RowShape>,
    items: BTreeSet<(Shape, Shape)>,
}
thread_local! {
    static REPORTS: RefCell<Option<Reports>> = const {RefCell::new(None)};
}

impl Reports {
    fn read(&mut self, d: &Driver<'_>, mut data: &Data, site: &Node) -> Shape {
        let mut path = Vec::new();
        while let Data::Symbol(Tag::Enum(k), arg) = data {
            path.push((k.owner, k.tag));
            let Some(arg) = arg else { return (path, None) };
            data = arg;
        }
        let shape = lists::row_shape(d, data, site).unwrap();
        let id = if let Some(i) = self.layouts.iter().position(|s| s == &shape) {
            i
        } else {
            self.layouts.push(shape);
            self.layouts.len() - 1
        };
        (path, Some(id))
    }
}

pub(super) fn observe(d: &Driver<'_>, value: &Data, slots: &Data, site: &Node) {
    REPORTS.with_borrow_mut(|state| {
        let Some(rs) = state else { return };
        let from = rs.read(d, value, site);
        let to = rs.read(d, slots, site);
        rs.items.insert((from, to));
    });
}

fn recipe((path, layout): &Shape, option: [Key; 2]) -> String {
    let tags = path
        .iter()
        .map(|&(owner, tag)| {
            if (owner, tag) == (option[0].owner, option[0].tag) {
                ".prelude 1".into()
            } else if (owner, tag) == (option[1].owner, option[1].tag) {
                ".prelude 0".into()
            } else {
                format!(".nominal {owner} {tag}")
            }
        })
        .collect::<Vec<_>>()
        .join(", ");
    let layout = layout.map_or_else(|| "none".into(), |i| format!("some {i}"));
    format!("⟨[{tags}], {layout}⟩")
}

#[test]
fn check_tagged_rows() {
    let lib = Prelude::standard().unwrap();
    let option = lib.option_tags().unwrap();
    REPORTS.set(Some(Reports::default()));
    for e in [
        "B::stop",
        "B::one i",
        "B::two i (i+1)",
        "just (B::one i)",
        "just (just B::stop)",
        "if i==2: nil else: just (B::one i)",
    ] {
        let src = format!("enum B=stop | one int | two int int\nmy a=[1,2,3].map (\\i -> {e})\na");
        let program = lib
            .compile_script(src.clone().into())
            .unwrap_or_else(|e| panic!("{src}: {e:?}"));
        program.run(&mut Vec::new(), 256).unwrap();
    }
    let reports = REPORTS.take().unwrap();
    let mut output = String::from("import Yulang.TaggedRows\nopen Yulang.TaggedRows.Replay\n");
    let mut altered = false;
    for (src, dst) in reports.items {
        assert_eq!(src, dst);
        let expected = recipe(&src, option);
        let actual = recipe(&dst, option);
        writeln!(
            output,
            "example : check {expected} {actual} = true := by decide +kernel"
        )
        .unwrap();
        if !altered && dst.0.len() > 1 && dst.1.is_some() {
            let mut owner = dst.clone();
            owner.0.last_mut().unwrap().0 += 1;
            let mut tag = dst.clone();
            tag.0.last_mut().unwrap().1 += 1;
            for bad in [owner, tag, (dst.0[1..].to_vec(), dst.1), (dst.0, None)] {
                let changed = recipe(&bad, option);
                writeln!(
                    output,
                    "example : check {expected} {changed} = false := by decide +kernel"
                )
                .unwrap();
            }
            altered = true;
        }
    }
    assert!(altered);
    if let Ok(path) = std::env::var("YULANG_TAGGED_ROWS") {
        std::fs::write(path, output).unwrap();
    }
}
