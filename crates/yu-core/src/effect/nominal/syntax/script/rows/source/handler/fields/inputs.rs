//! FieldInputs.Replay.check_iff, for declared and anonymous receivers
//! selected after reopening an input. Read membership from the original
//! declaration or the solved receiver, independently of the selector.
use super::*;
use std::{cell::RefCell, fmt::Write};

#[derive(Debug)]
struct Report {
    owner: Option<(usize, bool)>,
    found: bool,
    selected: bool,
}

thread_local! {
    static REPORTS: RefCell<Option<Vec<Report>>> = const { RefCell::new(None) };
    static COMPANIONS: RefCell<Option<Vec<(bool,bool,bool)>>> = const { RefCell::new(None) };
}

pub(super) fn companion(scheme: Option<&Scheme>, selected: bool) {
    COMPANIONS.with_borrow_mut(|reports| {
        if let Some(reports) = reports {
            let pure = scheme.is_some_and(|s| match &s.ty {
                Ty::Arrow(_, effects, _) => effects.result.len() + effects.families.len() == 0,
                _ => false,
            });
            reports.push((scheme.is_some(), pure, selected));
        }
    });
}

pub(super) fn nominal(
    d: &Driver<'_>,
    owner: &str,
    site: &text::FieldScope,
    name: &str,
    selected: bool,
) {
    REPORTS.with_borrow_mut(|rs| {
        if let Some(rs) = rs {
            let visible = d.bundled.public_layout(owner) || site.permits(owner);
            let found = d
                .shapes
                .get(owner)
                .is_some_and(|shape| shape.types.contains_key(name));
            rs.push(Report {
                owner: Some((d.attached.layouts[owner].id, visible)),
                found,
                selected,
            });
        }
    });
}

pub(super) fn record(g: &Graph, solved: &Graph, source: Id, row: Id) {
    REPORTS.with_borrow_mut(|rs| {
        if let Some(rs) = rs {
            for key in g.field_reads[&row].keys() {
                let found = solved.products[&source].contains_key(key);
                rs.push(Report {
                    owner: None,
                    found,
                    selected: true,
                });
            }
        }
    });
}

#[test]
fn check_field_inputs() {
    let lib = Prelude::standard().unwrap();
    let mut output =
        String::from("import Yulang.CompanionInputs\nopen Yulang.FieldInputs.Replay\n");
    let mut changed = false;
    let mut record = false;
    for code in [
        "struct A {x:int,y:bool}\nmy get p=p.x\nget (A {x:3,y:false})",
        "struct B 'a {x:'a}\nmy get p=p.x\n[B {x:4}].map get",
        "struct D {x:int,y:bool}\nmy get p=(p.x,p.y)\nget {x:3,y:true}",
        "struct A {x:int,y:bool}\nmy get p=(p.x,p.y)\nmy wrap p=get p\nwrap (A {x:4,y:true})",
    ] {
        REPORTS.set(Some(Vec::new()));
        let (script, _) = lib.inspect_script(code.into()).unwrap();
        let reports = REPORTS.take().unwrap();
        assert!(!reports.is_empty(), "{code}");
        script.run(&mut Vec::new(), 512).unwrap();
        for r in reports {
            assert!(r.selected, "{code}: {r:?}");
            let receiver = match r.owner {
                Some((id, visible)) => {
                    if !changed {
                        changed = true;
                        for args in [
                            format!(".record {} (.nominal {id} {visible})", r.found),
                            format!(".read false (.nominal {id} {visible})"),
                            format!(".read {} (.nominal {id} false)", r.found),
                        ] {
                            writeln!(
                                output,
                                "example : check {args} = false := by decide +kernel"
                            )
                            .unwrap();
                        }
                    }
                    format!("(.nominal {id} {visible})")
                }
                None => {
                    record = true;
                    ".record".into()
                }
            };
            writeln!(
                output,
                "example : check .read {} {receiver} = {} := by decide +kernel",
                r.found, r.selected
            )
            .unwrap();
        }
    }
    assert!(changed && record);
    for code in [
        "my g x=x.starts_with \"d\"\ng \"dog\"",
        "my g x=x.trim.len\nmy h x=g x\nh \" dog \"",
        "my g x=x.first\ng [1,2]",
    ] {
        COMPANIONS.set(Some(Vec::new()));
        let (script, _) = lib.inspect_script(code.into()).unwrap();
        let reports = COMPANIONS.take().unwrap();
        assert!(!reports.is_empty(), "{code}");
        script.run(&mut Vec::new(), 512).unwrap();
        for (found, pure, selected) in reports {
            assert!(selected, "{code}");
            writeln!(output,"example : Yulang.CompanionInputs.Replay.check .read true {found} {pure} = {selected} := by decide +kernel").unwrap();
        }
    }
    for args in [
        ".record true true true",
        ".read true false true",
        ".read true true false",
        ".read false true true",
    ] {
        writeln!(
            output,
            "example : Yulang.CompanionInputs.Replay.check {args} = false := by decide +kernel"
        )
        .unwrap();
    }
    if let Ok(path) = std::env::var("YULANG_FIELD_INPUTS") {
        std::fs::write(path, output).unwrap();
    }
}
