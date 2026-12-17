//! A bound in an implementation's premises permits several choices.
//! A second dictionary lookup observes the actual output, not the cap.
use super::*;

const OPEN: &str = "act ask:
    our get: () -> int
role F 'a:
    type v
    type e
    our a.f: [e] v
impl F int {type v=int; type e=[ask]; our x.f=ask::get()}
impl F float {type v=int; type e=[]; our x.f=99}
impl F bool {type v=int; type e=[]; our x.f=1}
struct w 't {x:'t}
impl F (w 't) where F('t,v=float):
    type v=int
    type e=[]
    our p.f=p.x.f.f
our read ()=(w {x:true}).f
catch read (): ask::get(),_ -> 42";

#[test]
fn a_scalar_ceiling_is_not_a_key() {
    // Treating v as float here used to give read: () -> int although
    // the int implementation ran and the outer handler returned 42.
    for expr in [
        "p.x.f.f",
        "{my x=p.x.f; x.f}",
        "(p.x.f,0).0.f",
        "(if true: p.x.f else: 1).f",
        "(p.x.f+1).f",
        "{my x=p.x.f; my y:float=x; x.f}",
    ] {
        assert_eq!(
            reject(OPEN.replace("p.x.f.f", expr)),
            Cause::InconsistentTypes,
            "{expr}"
        );
    }
    for name in ["rat", "frac"] {
        assert_eq!(
            reject(OPEN.replace("float", name)),
            Cause::InconsistentTypes
        );
        let cast = OPEN
            .replace("float", name)
            .replace("p.x.f.f", &format!("{{my y:{name}=p.x.f; y.f}}"));
        assert_eq!(compile(&cast).run(&mut Vec::new(), 64).unwrap(), ["99"]);
    }
    for clause in [
        "",
        " where F('t,v='v), F('t,v=float)",
        " where F('t,v=float), F('t,v='v)",
    ] {
        let prog = OPEN
            .replace(" where F('t,v=float)", clause)
            .replace("p.x.f.f", "{my x=p.x.f; my y:float=x; x.f}");
        assert_eq!(reject(prog), Cause::InconsistentTypes);
    }
}

#[test]
fn a_conversion_or_an_independent_lower_can_stabilize_the_key() {
    for expr in [
        "{my x=p.x.f; my y:float=x; y.f}",
        "(if true: p.x.f else: 1.0).f",
        "(p.x.f+1.0).f",
    ] {
        let prog = OPEN.replace("p.x.f.f", expr);
        let script = compile(&prog);
        assert_eq!(script.run(&mut Vec::new(), 64).unwrap(), ["99"], "{expr}");
    }
    let inferred = OPEN
        .replace(" where F('t,v=float)", "")
        .replace("p.x.f.f", "{my x=p.x.f; my y:float=x; y.f}");
    assert_eq!(compile(&inferred).run(&mut Vec::new(), 64).unwrap(), ["99"]);
}

#[test]
fn a_keyed_method_checks_the_same_condition_as_a_receiver() {
    let source = "act ask:
    our get: () -> int
role Pick 'a 'k:
    type v
    type e
    our a.pick: 'k -> [e] v
struct c {n:int} with:
    impl Pick int {type v=int; type e=[ask]; our p.pick _=ask::get()}
    impl Pick float {type v=int; type e=[]; our p.pick _=99}
    impl Pick bool {type v=int; type e=[]; our p.pick _=1}
struct w 't {x:'t}
impl Pick (w 't) int where Pick('t,bool,v=float):
    type v=int
    type e=[]
    our p.pick _=(c {n:0}).pick (p.x.pick true)
our read ()=(w {x:c {n:0}}).pick 5";
    assert_eq!(reject(source.into()), Cause::InconsistentTypes);
    let converted = source.replace("(p.x.pick true)", "{my y:float=p.x.pick true; y}");
    assert_eq!(
        compile(&format!("{converted}\nread ()"))
            .run(&mut Vec::new(), 64)
            .unwrap(),
        ["99"]
    );
}

#[test]
fn two_outputs_with_the_same_ceiling_are_not_equal() {
    let source = "role F 'a:
    type v
    our a.f: v
impl F bool {type v=int; our x.f=1}
struct pair 'x 'y {a:'x,b:'y}
impl F (pair 'x 'y) where F('x,v='v), F('y,v='v):
    type v=int
    our p.f=9
struct w 'x 'y {a:'x,b:'y}
impl F (w 'x 'y) where F('x,v=float), F('y,v=float):
    type v=int
    our p.f=(pair {a:p.a,b:p.b}).f";
    assert_eq!(reject(source.into()), Cause::InconsistentTypes);
    for premise in [
        "F('x,v=int), F('y,v=int)",
        "F('x,v='v), F('y,v='v), F('x,v=float)",
    ] {
        let prog = source.replace("F('x,v=float), F('y,v=float)", premise);
        assert_eq!(
            compile(&format!("{prog}\n(w {{a:true,b:true}}).f"))
                .run(&mut Vec::new(), 64)
                .unwrap(),
            ["9"]
        );
    }
}

const PASS_ROWS: &str = "act ask:
    our get: () -> int
role F 'a:
    type v
    type e
    our a.f: [e] v
impl F bool {type v=int; type e=[]; our x.f=1}
impl F str {type v=int; type e=[ask]; our x.f=ask::get()}
struct pair 'x 'y {a:'x,b:'y}
impl F (pair 'x 'y) where F('x,v=int,e='r), F('y,v=int,e='r):
    type v=int
    type e=[]
    our p.f=9
struct w 'x 'y {a:'x,b:'y}
impl F (w 'x 'y) where F('x,v=int,e='[ask]), F('y,v=int,e='[ask]):
    type v=int
    type e=[]
    our p.f=(pair {a:p.a,b:p.b}).f";

#[test]
fn row_identity_uses_the_representative_or_forced_emptiness() {
    // This needs to be caught even before a caller instantiates w.
    assert_eq!(reject(PASS_ROWS.into()), Cause::InconsistentTypes);
    let caps = "F('x,v=int,e='[ask]), F('y,v=int,e='[ask])";
    assert_eq!(
        reject(PASS_ROWS.replace(caps, &caps.replacen("[ask]", "[]", 1))),
        Cause::InconsistentTypes
    );
    for premise in [
        "F('x,v=int,e='[]), F('y,v=int,e='[])",
        "F('x,v=int,e='z), F('y,v=int,e='z), F('x,e='[ask])",
        "F('x,e='[ask]), F('x,v=int,e='z), F('y,v=int,e='z)",
    ] {
        let src = PASS_ROWS.replace(caps, premise);
        assert_eq!(
            compile(&format!("{src}\n(w {{a:true,b:true}}).f"))
                .run(&mut Vec::new(), 64)
                .unwrap(),
            ["9"]
        );
    }
}

#[test]
fn projection_keeps_the_actual_row_when_a_callee_only_needs_a_bound() {
    let src=PASS_ROWS
        .replace("e='r","e='[ask]")
        .replace("impl F (w 'x 'y) where F('x,v=int,e='[ask]), F('y,v=int,e='[ask]):\n    type v=int\n    type e=[]",
            "impl F (w 'x 'y) where F('x,v=int,e='z), F('y,v=int,e='z), F('x,e='[ask]):\n    type v=int\n    type e='z");
    let both = format!(
        "{src}\nour pure ()=(w {{a:true,b:true}}).f\nour effect ()=(w {{a:\"x\",b:\"y\"}}).f"
    );
    check(
        &both,
        &[("pure", "() -> int"), ("effect", "() -> [ask] int")],
    );
    assert_eq!(
        reject(format!("{src}\n(w {{a:true,b:\"y\"}}).f")),
        Cause::InconsistentTypes
    );
}

#[test]
fn a_nested_premise_waits_for_late_scalar_producers() {
    let base = "role F 'a:
    type v
    our a.f: v
impl F bool {type v=float; our x.f=1.0}
struct tag 't {x:'t}
impl F (tag 't):
    type v='t
    our p.f=p.x
struct w 't 's {a:'t,b:'s}
impl F (w 't 's) where F('t,v='v), F('s,v='v):
    type v=int
    our p.f=9
our read ()=(w {a:tag {x:(true.f+1)},b:tag {x:1}}).f";
    for condition in ["F('t,v='v), F('s,v='v)", "F('t,v=int)"] {
        for rhs in [
            "true.f+1",
            "if true: 1 else: true.f",
            "if true:true.f else:1",
        ] {
            let src = base
                .replace("F('t,v='v), F('s,v='v)", condition)
                .replace("true.f+1", rhs);
            assert_eq!(reject(src.clone()), Cause::InconsistentTypes);
            // The extra wave must also be retried on success.
            let ok = src.replace("v=float; our x.f=1.0", "v=int; our x.f=7");
            check(&ok, &[("read", "() -> int")]);
            assert_eq!(
                compile(&format!("{ok}\nread ()"))
                    .run(&mut Vec::new(), 64)
                    .unwrap(),
                ["9"]
            );
        }
    }
}

#[test]
fn a_rigid_producer_cannot_be_hidden_behind_an_integer() {
    let template = "role F 'a:
    type v
    our a.f: v
struct tag 't {x:'t}
impl F (tag 't):
    type v='t
    our p.f=p.x
struct w 't {a:'t}
impl F (w 't) where F('t,v=int):
    type v=int
    our p.f=9
struct other 'a {v:'a}
impl F (other 'a):
    type v=int
    our p.f=(w {a:tag {x:(if true: 1 else: p.v)}}).f";
    assert_eq!(reject(template.into()), Cause::InconsistentTypes);
    let projected = template
        .replace("impl F (other 'a):", "impl F (other 'a) where F('a,v='v):")
        .replace("else: p.v", "else: p.v.f");
    assert_eq!(reject(projected.clone()), Cause::InconsistentTypes);
    compile(&projected.replace("v='v", "v=int"));
}
