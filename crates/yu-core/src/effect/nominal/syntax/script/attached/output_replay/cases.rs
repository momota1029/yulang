//! Each program is compiled through the script entry point. None expects
//! InconsistentTypes, even if the bad method is never executed.
const F: &str = "act ask:
    our get: () -> int
act log:
    our note: () -> int
role F 'a:
    type v
    type e
    our a.f: [e] v
impl F int {type v=int; type e=[ask]; our x.f=ask::get()}
impl F float {type v=int; type e=[]; our x.f=99}
impl F rat {type v=int; type e=[]; our x.f=99}
impl F bool {type v=int; type e=[]; our x.f=1}
impl F str {type v=int; type e=[ask]; our x.f=ask::get()}";

const TAG: &str = "role F 'a:
    type v
    our a.f: v
impl F bool {type v=float; our x.f=1.0}
struct tag 't {x:'t}
impl F (tag 't):
    type v='t
    our p.f=p.x
struct w 't {a:'t}
impl F (w 't) where F('t,v=int):
    type v=int
    our p.f=9";

pub(super) fn unbound_weak() -> String {
    format!(
        "{F}
my id x=x
my pick p=(if true: p.0 else: 2.0).f
my w=id pick"
    )
}

pub(super) fn programs() -> Vec<(String, Option<&'static str>)> {
    let mut cases = vec![(format!("{F}\nour read (x:float)=x.f\nread 2"), Some("99"))];
    cases.push((format!("{}\nw (1,1)", unbound_weak()), Some("99")));
    cases.push((
        format!(
            "{F}
my id x=x
my pick p=p.0.f+p.1.f
my w=id pick
our read ()=w (1,true)
our other ()=w (2.0,false)
read ()"
        ),
        Some("100"),
    ));
    cases.push((
        "act ask:
    our get: () -> int
role F 'a:
    type v
    type e
    our a.f: [e] v
impl F int {type v=int; type e=[]; our x.f=55}
impl F float {type v=int; type e=[ask]; our x.f=ask::get()}
my id x=x
my pick p=(if true: p.0 else: 1).f
my w=id pick
our read (): [] int=w (1,1)
our other ()=w (2.0,1)"
            .into(),
        None,
    ));
    let defaults = "my own {u=(1,2), z=(3,4)}=u.0";
    cases.push((
        format!("{defaults}\nour read ()=own {{z:true,}}\nread ()"),
        Some("1"),
    ));
    cases.push((format!("{defaults}\nour read ()=own {{u:(true,),}}"), None));
    let keyed = "role Pick 'a 'k:
    type v
    type e
    our a.pick: 'k -> [e] v
struct c {n:int} with:
    impl Pick int:
        type v=int
        type e=[ask]
        our p.pick _=ask::get()";
    for (result, body, answer) in [
        ("n", "(go 2).f", "42"),
        ("n", "(c {n:0}).pick (go 2)", "42"),
        ("true", "(go 2).f", "1"),
        ("\"z\"", "(go 2).f", "42"),
    ] {
        let closed = format!("my go n = if n==0:{result} else: go ((n-2)+1)");
        cases.push((
            format!(
                "{F}\n{keyed}\n{closed}\nour read ()={body}\ncatch read (): ask::get(),_ -> 42"
            ),
            Some(answer),
        ));
    }
    // First read must wait for true.f, then see the rational floor.
    cases.push((
        format!("{F}\nour read ()=((true.f / 2) + 1).f\ncatch read (): ask::get(),_ -> 42"),
        Some("99"),
    ));
    for (cap, body, expected) in [
        ("float", "p.x.f.f", None),
        ("rat", "p.x.f.f", None),
        ("float", "{my y:float=p.x.f; y.f}", Some("99")),
        ("float", "(if true: p.x.f else: 1.0).f", Some("99")),
    ] {
        cases.push((
            format!(
                "{F}
struct w 't {{x:'t}}
impl F (w 't) where F('t,v={cap}):
    type v=int
    type e=[]
    our p.f={body}
our read ()=(w {{x:true}}).f
catch read (): ask::get(),_ -> 42"
            ),
            expected,
        ));
    }
    // Both varying producers contribute to a single key.
    cases.push((
        format!(
            "{F}
struct w 'x 'y {{a:'x,b:'y}}
impl F (w 'x 'y) where F('x,v=float), F('y,v=float):
    type v=int
    type e=[]
    our p.f=(if true: p.a.f else: p.b.f).f"
        ),
        None,
    ));
    // Selecting the inner dictionary supplies the result of true.f.
    let delayed = format!("{TAG}\n(w {{a:tag {{x:(true.f+1)}}}}).f");
    cases.push((
        delayed.replace("v=float; our x.f=1.0", "v=int; our x.f=7"),
        Some("9"),
    ));
    cases.push((delayed, None));
    cases.push((
        format!(
            "{TAG}
struct other 'a {{v:'a}}
impl F (other 'a):
    type v=int
    our p.f=(w {{a:tag {{x:(if true: 1 else: p.v)}}}}).f"
        ),
        None,
    ));
    for (premises, argument, expected) in [
        ("F('x,v=int,e='[ask]), F('y,v=int,e='[ask])", "true", None),
        ("F('x,v=int,e='[]), F('y,v=int,e='[])", "true", Some("9")),
        (
            "F('x,v=int,e='r), F('y,v=int,e='r), F('x,e='[ask,log]), F('x,e='[log])",
            "true",
            Some("9"),
        ),
        ("F('x,v=int,e='[]), F('y,v=int,e='[])", "\"x\"", None),
        (
            "F('x,v=int,e='r), F('y,v=int,e='r), F('x,e='[ask,log]), F('x,e='[ask])",
            "\"x\"",
            Some("9"),
        ),
    ] {
        cases.push((
            format!(
                "{F}
struct pair 'x 'y {{a:'x,b:'y}}
impl F (pair 'x 'y) where F('x,v=int,e='r), F('y,v=int,e='r):
    type v=int
    type e=[]
    our p.f=9
struct w 'x 'y {{a:'x,b:'y}}
impl F (w 'x 'y) where {premises}:
    type v=int
    type e=[]
    our p.f=(pair {{a:p.a,b:p.b}}).f
(w {{a:{argument},b:{argument}}}).f"
            ),
            expected,
        ));
    }
    cases.extend([
        (
            "my first p=p.0\n(first (1,), first (\"x\",2), first (true,2,3))".into(),
            Some("(1, \"x\", true)"),
        ),
        ("my second p=p.1\nour bad ()=second (1,)".into(), None),
        (
            "my keep a p=p.0\nmy own p={my q=keep 0; q p}\nour bad (): str=own (1,2)".into(),
            None,
        ),
        (
            format!("{F}\nmy first p=p.0\nour bad (): [] int=(first (1,2.0)).f"),
            None,
        ),
    ]);
    for (value, call) in [("pick", "w"), ("(pick,1)", "w.0")] {
        let body = format!("{F}\nmy pick ((x,y))=(if true: x else: 1).f\nmy w={value}");
        cases.push((
            format!("{body}\nour read (): [] int={call} (2.0,1)\nread ()"),
            Some("99"),
        ));
        cases.push((format!("{body}\nour bad (): [] int={call} (1,1)"), None));
    }
    cases.push((
        "my id x=x\nmy first p=p.0\nmy q=id first\nmy own p=q p\nour read ()=own (1,2)\nread ()"
            .into(),
        Some("1"),
    ));
    cases.push((
        format!("{F}\nmy own {{u=(1,2)}}=u.0.f\nmy id x=x\nmy w=id own\nour read ()=w {{u:(2.0,1),}}\nread ()"),
        Some("99"),
    ));
    cases.push((
        format!(
            "{F}\nmy own {{u}}=u.0.f\nmy id x=x\nmy w=id own\nour read ()=w {{u:(2.0,1),}}\nread ()"
        ),
        Some("99"),
    ));
    cases
}
