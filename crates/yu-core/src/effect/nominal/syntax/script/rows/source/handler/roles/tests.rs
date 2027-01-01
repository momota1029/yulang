use super::*;
use std::cell::Cell;

thread_local! {
    pub(in super::super) static INFIX: Cell<usize> = const { Cell::new(0) };
    pub(super) static CLOSED: Cell<usize> = const { Cell::new(0) };
    pub(super) static OPEN: Cell<usize> = const { Cell::new(0) };
    pub(in super::super) static VIA_INPUT: Cell<usize> = const { Cell::new(0) };
    static WATCH: Cell<Option<&'static str>> = const { Cell::new(None) };
}

// Scope the check to the tested name. The prelude can also run probes.
pub(in super::super) fn probe(dots: &[Dot]) {
    if let Some(watched) = WATCH.get() {
        assert!(
            !dots
                .iter()
                .any(|d| matches!(&d.key, Field::Name(n) if n == watched)),
            "unexpected probe for {watched}"
        );
    }
}

#[test]
fn constructor_checks_the_argument_and_keeps_the_row_latent() {
    let lib = Prelude::standard().unwrap();
    let src = "act ask:
    our get: int -> int
role Inspect 'a:
    type value
    type eff
    our a.inspect: int -> [eff] value
struct box {v:int}
impl Inspect box:
    type value=int
    type eff=[ask]
    our b.inspect n = ask::get (n+b.v)
our later () = (box {v:5}).inspect
catch later() 6: ask::get n,k -> k n";
    CLOSED.take();
    let (script, types) = lib.inspect_script(src.into()).unwrap();
    assert!(CLOSED.take() > 0);
    assert_eq!(types[0].1.as_deref(), Some("() -> int -> [ask] int"));
    assert_eq!(script.run(&mut Vec::new(), 20).unwrap(), ["11"]);
    let prefix = src.split("our later").next().unwrap();
    let bad = format!("{prefix}our bad () = (box {{v:5}}).inspect false");
    let diagnostic = lib.inspect_script(bad.into()).err().unwrap();
    assert_eq!(diagnostic.cause, Cause::InconsistentTypes);
}

#[test]
fn open_calls_generalize_the_same_requirement_without_a_probe() {
    let lib = Prelude::standard().unwrap();
    let src = "role Read 'a 'k:
    type item
    our a.read: 'k -> item
our helper d k =
    my x = d.read k
    d.read k";
    OPEN.take();
    WATCH.set(Some("read"));
    let (_, types) = lib.inspect_script(src.into()).unwrap();
    assert!(OPEN.take() >= 2);
    WATCH.set(None);
    assert_eq!(
        types[0].1.as_deref(),
        Some("'a -> 'b -> 'c where 'a: Read('b, item = 'c)")
    );
}

#[test]
fn declared_field_keeps_priority() {
    let lib = Prelude::standard().unwrap();
    let src = "role Decode 'a:
    our a.decode: int
struct tag {decode:str}
impl Decode tag:
    our t.decode = 1
(tag {decode:\"field\"}).decode";
    CLOSED.take();
    OPEN.take();
    let (script, _) = lib.inspect_script(src.into()).unwrap();
    assert_eq!((CLOSED.take(), OPEN.take()), (0, 0));
    assert_eq!(script.run(&mut Vec::new(), 20).unwrap(), ["\"field\""]);
}

#[test]
fn associated_output_supplies_the_next_receiver() {
    let lib = Prelude::standard().unwrap();
    let src = "role Unpack 'a:
    type item
    our a.unpack: item
struct outer {n:int}
struct inner {v:int}
impl Unpack outer:
    type item=inner
    our o.unpack = inner {v:o.n}
impl Unpack inner:
    type item=int
    our i.unpack = i.v
(outer {n:7}).unpack.unpack";
    CLOSED.take();
    let (script, _) = lib.inspect_script(src.into()).unwrap();
    assert!(CLOSED.take() >= 2);
    assert_eq!(script.run(&mut Vec::new(), 20).unwrap(), ["7"]);
}

#[test]
fn unrelated_infix_method_keeps_the_scalar_path_and_the_declared_receiver() {
    let lib = Prelude::standard().unwrap();
    let src = "struct counter {value:int} with:
    our c.add n = c.value - n
our twice x = x + x
twice 4
(counter {value:9}) + 2";
    INFIX.take();
    let (script, _) = lib.inspect_script(src.into()).unwrap();
    assert!(INFIX.take() > 0);
    assert_eq!(script.run(&mut Vec::new(), 100).unwrap(), ["8", "7"]);
}

#[test]
fn same_name_candidates_keep_their_receivers_and_field_priority() {
    let src = r#"struct increment {value:int} with:
    our x.add y = x.value+y
struct decrement {value:int} with:
    our x.add y = x.value-y
struct row {add:str}
say ((increment {value:4})+3,(decrement {value:4})+3,(row {add:"field"}).add,4+3)"#;
    let (script, _) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    let mut output = Vec::new();
    script.run(&mut output, 30).unwrap();
    assert_eq!(output, b"(7, 1, field, 7)\n");
}

#[test]
fn visible_declared_fields_can_be_selected_before_the_probe() {
    let lib = Prelude::standard().unwrap();
    let source = r#"struct point {abscissa:int, ordinate:int}
our shift (p:point) = p.abscissa + p.ordinate
say: shift (point {abscissa:7, ordinate:4})"#;
    WATCH.set(Some("abscissa"));
    let (script, _) = lib.inspect_script(source.into()).unwrap();
    WATCH.set(None);
    let mut output = Vec::new();
    script.run(&mut output, 30).unwrap();
    assert_eq!(output, b"11\n");

    let bad = source.replace("p.abscissa + p.ordinate", "p.abscissa + false");
    assert!(lib.inspect_script(bad.into()).is_err());
}

#[test]
fn a_field_read_through_an_unambiguous_receiver_keeps_the_original_projection() {
    let lib = Prelude::standard().unwrap();
    let source = r#"struct item {x1:int,other:int}
struct row {a:item,b:item}
our f (p:row) = p.a.x1
my a = item {x1:9,other:7}
say: f (row {a:a,b:a})"#;
    VIA_INPUT.take();
    let (script, _) = lib.inspect_script(source.into()).unwrap();
    assert!(VIA_INPUT.take() > 0);
    let mut out = Vec::new();
    script.run(&mut out, 30).unwrap();
    assert_eq!(out, b"9\n");
    let bad = source.replace("p.a.x1", "p.a.x1 + false");
    let err = lib.inspect_script(bad.into()).err().unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
}

#[test]
fn field_worklist_follows_branches_in_declaration_order() {
    let lib = Prelude::standard().unwrap();
    let source = r#"struct leaf {serial:int}
struct pair {left:leaf, right:leaf}
struct tree {root:pair}
my read (t:tree) = (t.root.left.serial, t.root.right.serial)
my p = pair {left:leaf {serial:3},right:leaf {serial:7}}
say: read (tree {root:p})"#;
    VIA_INPUT.take();
    WATCH.set(Some("serial"));
    let (script, _) = lib.inspect_script(source.into()).unwrap();
    WATCH.set(None);
    assert!(VIA_INPUT.take() >= 6);
    let mut output = Vec::new();
    script.run(&mut output, 64).unwrap();
    assert_eq!(output, b"(3, 7)\n");

    let bad = source.replace("t.root.right.serial", "t.root.right.serial + false");
    let err = lib.inspect_script(bad.into()).err().unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
}

#[test]
fn field_worklist_leaves_unknown_owners_and_non_fields_to_resolution() {
    let lib = Prelude::standard().unwrap();
    let source = r#"struct child {label:str}
struct parent {item:child}
my f (t:parent) = t.item.label.starts_with "d"
my g t = t.item.label
my v = parent {item:child {label:"dog"}}
say: (f v,g v,g {item:{label:7,},})"#;
    let (script, _) = lib.inspect_script(source.into()).unwrap();
    let mut output = Vec::new();
    script.run(&mut output, 64).unwrap();
    assert_eq!(output, b"(true, dog, 7)\n");
}

#[test]
fn declared_fields_and_brackets_can_share_the_first_wave() {
    let lib = Prelude::standard().unwrap();
    let source = r#"struct sample {scores:list int, bias:int}
my read (m:sample) i = (m.scores[i],m.bias,m.scores[0])
say: read (sample {scores:[3,7],bias:5}) 1"#;
    WATCH.set(Some("scores"));
    let result = lib.inspect_script(source.into());
    WATCH.set(None);
    let (script, _) = result.unwrap();
    let mut out = Vec::new();
    script.run(&mut out, 64).unwrap();
    assert_eq!(out, b"(7, 5, 3)\n");
}
