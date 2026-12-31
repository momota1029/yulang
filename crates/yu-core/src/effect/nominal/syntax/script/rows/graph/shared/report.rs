//! Check the weak tuple choices against the capture graph, including
//! child edges below records. The selected set comes from emitted shapes.
use super::*;
use crate::effect::nominal::syntax::Prelude;
use std::{cell::RefCell, fmt::Write};

thread_local! {
    static REPORTS: RefCell<Option<BTreeSet<Report>>> = const { RefCell::new(None) };
}

#[derive(Default, PartialEq, Eq, PartialOrd, Ord)]
struct Report {
    roots: Vec<Id>,
    constructed: Vec<Id>,
    barriers: Vec<Id>,
    fields: Vec<(Id, Id)>,
    payloads: Vec<(Id, Id)>,
    elements: Vec<(Id, Id)>,
    other: Vec<(Id, Id)>,
    tuples: Vec<Id>,
    required: Vec<Id>,
    selected: Vec<Id>,
}

pub(super) fn capture(g: &Graph, emitted: &Ports) {
    REPORTS.with_borrow_mut(|reports| {
        let Some(reports) = reports else { return };
        let mut r = Report::default();
        r.roots.extend(g.shared.values.values().copied());
        r.roots.sort_unstable();
        for (i, p) in g.ports.iter().enumerate() {
            if p.item_origin == ItemOrigin::Construction {
                r.constructed.push(i);
            }
            if p.item_origin == ItemOrigin::Declaration || p.annotated() {
                r.barriers.push(i);
            }
            if g.required.contains_key(&i) {
                r.required.push(i);
            }
            if let Some(a) = p.arrow_in(i, &g.arrows, &g.wide_arrows) {
                r.other.extend([(i, a.input), (i, a.output)]);
            }
            if let Some(item) = g.list_center(i) {
                r.elements.push((i, item));
            }
            if let Some((head, item)) = g.variants.get(&i) {
                if g.option_head(head) {
                    r.payloads.push((i, *item));
                } else {
                    r.other.push((i, *item));
                }
            }
            if let Some(fields) = g.products.get(&i) {
                if product::tuple(fields) {
                    r.tuples.push(i);
                }
                r.fields.extend(fields.values().map(|&child| (i, child)));
            }
        }
        if r.tuples.is_empty() {
            return;
        }
        for (i, shape) in &emitted.shapes {
            if matches!(
                shape,
                Shape::Product {
                    open_tuple: true,
                    ..
                }
            ) {
                r.selected.push(*i);
            }
        }
        r.selected.sort_unstable();
        reports.insert(r);
    });
}

#[test]
fn check_weak_products() {
    let lib = Prelude::standard().unwrap();
    REPORTS.with_borrow_mut(|rs| *rs = Some(BTreeSet::new()));
    for form in [
        "({a:T,n:0})",
        "({a:just T,n:0})",
        "(T,0)",
        "({a:[T],n:0})",
        "({a:({x:T,}),n:0})",
    ] {
        let x = form.replace('T', "(1,2)");
        let y = form.replace('T', "(3,4,5)");
        let src = format!("my $z=[{x},{y}]\n&z[0]={y}\n$z");
        lib.compile_script(src.into()).unwrap();
    }
    let bad = "my $z=[{a:(1,2),n:0},{a:(3,4,5),n:0}]\n&z[0]={a:(3,4,5),n:0}\n$z[0].a.0";
    let err = lib.compile_script(bad.into()).err().expect(bad);
    assert_eq!(err.cause, Cause::InconsistentTypes);
    let rs = REPORTS.with_borrow_mut(|rs| rs.take().unwrap());
    // The field edge is essential for this witness. The tuple is
    // neither a direct construction nor a list or option child.
    let (key, parent, fields) = rs
        .iter()
        .enumerate()
        .find_map(|(k, r)| {
            let &(parent, id) = r.fields.iter().find(|&&(p, x)| {
                !r.tuples.contains(&p)
                    && r.selected.contains(&x)
                    && !r.constructed.contains(&x)
                    && !r.elements.iter().chain(&r.payloads).any(|&(_, y)| y == x)
            })?;
            let kept: Vec<_> = r
                .fields
                .iter()
                .copied()
                .filter(|&e| e != (parent, id))
                .collect();
            Some((k, parent, kept))
        })
        .expect("no inherited tuple under a record key");
    let Ok(path) = std::env::var("YULANG_WEAK_PRODUCTS") else {
        return;
    };
    let mut text = String::from("import Yulang.WeakProducts\nopen Yulang.WeakProducts\n");
    for (i, r) in rs.iter().enumerate() {
        writeln!(
            text,
            "def v{i} : View := ⟨{:?}, {:?}, {:?}, {:?}, {:?}, {:?}, {:?}, {:?}, {:?}⟩
def s{i} : List Nat := {:?}
example : check v{i} s{i} = true := by decide +kernel",
            r.roots,
            r.constructed,
            r.barriers,
            r.fields,
            r.payloads,
            r.elements,
            r.other,
            r.tuples,
            r.required,
            r.selected
        )
        .unwrap();
    }
    writeln!(
        text,
        "example : check v{key} [] = false := by decide +kernel
example : check {{ v{key} with fields := {fields:?} }} s{key} = false := by decide +kernel
example : check {{ v{key} with required := s{key} }} s{key} = false := by decide +kernel
example : check {{ v{key} with barriers := s{key} }} s{key} = false := by decide +kernel
example : check v{key} ({parent} :: s{key}) = false := by decide +kernel"
    )
    .unwrap();
    std::fs::write(path, text).unwrap();
}
