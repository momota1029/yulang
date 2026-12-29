//! ReturnedLayouts.Replay. Recover the result expression from the
//! inferred variables, independently of the specialization result.
use super::*;
use std::{cell::RefCell, collections::BTreeSet, fmt::Write};

type Reports = BTreeSet<(String, String, Option<String>)>;

thread_local! {
    static REPORTS: RefCell<Option<Reports>> = const { RefCell::new(None) };
}

fn plan(d: &Driver<'_>, ty: &Ty, params: &[Option<Id>]) -> Option<String> {
    let child = |ty: &Ty| plan(d, ty, params);
    Some(match ty {
        Ty::List(_, item, ..) => format!("(.frame .rows {})", child(item)?),
        Ty::Enum(head, item) if head.is_option(d) => format!("(.frame .opt {})", child(item)?),
        Ty::Product(items, layout) if product::tuple(items) && items.len() == 2 && !layout.open => {
            let mut items = items.values();
            format!(
                "(.pair {} {})",
                child(items.next()?)?,
                child(items.next()?)?
            )
        }
        Ty::Output(origins, b) if *b == Bound::NEVER => {
            let mut options = origins.iter().map(|origin| {
                let i = params.iter().position(|id| *id == Some(*origin))?;
                Some(format!("(.input {i})"))
            });
            let first = options.next()??;
            options.try_fold(first, |left, right| {
                Some(format!("(.either {left} {})", right?))
            })?
        }
        Ty::Output(origins, b) if origins.is_empty() && scalar_row(*b) == Some(RowShape::Leaf) => {
            "(.fixed .leaf)".into()
        }
        _ => return None,
    })
}

pub(super) fn observe(
    d: &Driver<'_>,
    sig: &ReturnedSignature,
    args: &[Data],
    site: &Node,
    chosen: Option<&RowShape>,
) {
    REPORTS.with_borrow_mut(|rs| {
        let Some(rs) = rs else { return };
        let Some(offset) = sig.parameters.len().checked_sub(args.len()) else {
            return;
        };
        let ReturnedResult::Inferred(result) = &sig.result else {
            return;
        };
        let Some(p) = plan(d, result, &sig.parameters[offset..]) else {
            return;
        };
        if !p.contains(".input ") {
            return;
        }
        let Some(rows) = args
            .iter()
            .map(|a| row_shape(d, a, site)?.packet_report())
            .collect::<Option<Vec<_>>>()
        else {
            return;
        };
        let result = chosen.map(|row| row.packet_report().expect("a supported output packet"));
        rs.insert((format!("[{}]", rows.join(", ")), p, result));
    });
}

#[test]
fn check_returned_layouts() {
    let prelude = Prelude::standard().unwrap();
    REPORTS.set(Some(Reports::default()));
    for body in ["x", "y", "(y,x)", "(x,(y,x))", "just y", "[just (x,y)]"] {
        for (x, y) in [("1", "(2,3)"), ("(1,2)", "[3,4]"), ("[1,2]", "(just 3)")] {
            let src = format!(
                r"my f(n:int)=
    if n==0: (\x y -> {body})
    else:
        my lower=f (n-1)
        \x y -> lower x y
my g=f 2 {x}
g {y}"
            );
            prelude
                .compile_script(src.clone().into())
                .unwrap_or_else(|e| panic!("{src}: {e:?}"));
        }
    }
    let reports = REPORTS.take().unwrap();
    let mut text =
        String::from("import Yulang.ReturnedLayouts\nopen Yulang.ReturnedLayouts.Replay\n");
    let mut altered = false;
    for (args, p, row) in reports {
        let expected = row
            .as_ref()
            .map_or("none".to_string(), |r| format!("(some {r})"));
        writeln!(
            text,
            "example : check {args} {p} {expected} = true := by decide +kernel"
        )
        .unwrap();
        if !altered && row.is_some_and(|r| r != ".leaf") {
            for wrong in [
                format!("{args} {p} (some .leaf)"),
                format!("{args} {p} none"),
                format!("[] {p} {expected}"),
                format!("{args} (.fixed .leaf) {expected}"),
            ] {
                writeln!(text, "example : check {wrong} = false := by decide +kernel").unwrap();
            }
            altered = true;
        }
    }
    assert!(
        altered && text.contains("(.frame .rows ") && text.contains("(.pair "),
        "{text}"
    );
    if let Ok(path) = std::env::var("YULANG_RETURNED_LAYOUTS") {
        std::fs::write(path, text).unwrap();
    }
}
