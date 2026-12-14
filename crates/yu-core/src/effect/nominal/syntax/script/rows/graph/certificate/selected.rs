//! Compare the selected source arms, the open row scheme and the VM
//! for the same program. The observer handles only the outer requests.
use super::*;
use crate::effect::infer::Row;
use std::fmt::Write;

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str(OBSERVER);
    let cases = [
        ("ha(k 4)+ha(k 2)", "k 5", "ha", "hb", [24, 40, 20, 25]),
        ("ha(k 4)+log::note()", "k 5", "ha", "hb", [68, 40, 20, 25]),
        (
            "ha(k 4)+a::get()",
            "log::note()",
            "ha",
            "hb",
            [28, 40, 20, 30],
        ),
        ("ha(k 4)", "k 5", "ha", "id", [8, 40, 20, 40]),
        ("k 4", "hb(k 5)", "id", "hb", [20, 40, 20, 10]),
        (
            "log::note()",
            "hb(k 5)+log::note()",
            "ha",
            "hb",
            [30, 40, 20, 70],
        ),
        (
            "ha(k 4)+ha(k 2)+log::note()",
            "k 5 + k 6",
            "ha",
            "hb",
            [114, 40, 20, 51],
        ),
    ];
    let siblings = ("ha(k 4)", "hb(k 5)", "ha", "hb", [8, 40, 20, 10]);
    let pairs = cases
        .into_iter()
        .map(|c| (false, c))
        .chain([(true, siblings)]);
    for (j, (same_parent, (lhs, rhs, left, right, expected))) in pairs.enumerate() {
        let (other, owner, op, parents) = if same_parent {
            ("    our post: () -> int", "a", "a::post", "a,log")
        } else {
            ("act b:\n    our get: () -> int", "b", "b::get", "a,b,log")
        };
        let src = format!(
            "act a:
    our get: () -> int
{other}
act log:
    our note: () -> int
my ha(x:[a] _) = catch x: a::get(), k -> {lhs}
my hb(x:[{owner}] _) = catch x: {op}(), k -> {rhs}
my id x=x
our h c=if c: {left} else: {right}
our ra ()=a::get()
our rb ()={op}()
our note ()=log::note()
our f c d=h(c, if d: ra()+ra() else: rb()+rb())
my outer(x:[{parents}] _)=catch x:
    a::get(),k -> outer(k 10)
    {op}(),k -> outer(k 20)
    log::note(),k -> outer(k 30)
outer (f true true)
outer (f true false)
outer (f false true)
outer (f false false)"
        );
        let script = prelude
            .compile_script(src.as_str().into())
            .unwrap_or_else(|e| panic!("{src}\n{e:?}"));
        let schemes = script.schemes();
        let h = &schemes[0].1;
        let graph = h
            .branches_report
            .as_deref()
            .unwrap_or_else(|| panic!("{src}\n{h:?}"));
        let raw = |i: usize| {
            schemes[i]
                .1
                .activate(&[], &[Row::new()])
                .unwrap()
                .steps
                .remove(0)
        };
        let (a, b, log) = (raw(1), raw(2), raw(3));
        let key = |row: &Row| {
            assert_eq!(row.len(), 1);
            let k = row.iter().next().unwrap();
            (k.parent, k.op)
        };
        let (x, y, z) = (key(&a), key(&b), key(&log));
        assert_ne!(x, y);
        assert_eq!(x.0 == y.0, same_parent);
        let input = &a | &b;
        let active = h.activate(&[], &[Row::new(), input.clone()]).unwrap();
        let output = if matches!(j, 1 | 2 | 5 | 6) {
            &input | &log
        } else {
            input
        };
        assert_eq!(active.steps, [Row::new(), output.clone()]);
        assert_eq!(
            schemes[4]
                .1
                .activate(&[], &[Row::new(), Row::new()])
                .unwrap()
                .steps,
            [Row::new(), output]
        );
        let values: Vec<_> = script
            .run(&mut Vec::new(), 512)
            .unwrap()
            .into_iter()
            .map(|s| s.parse::<u64>().unwrap())
            .collect();
        assert_eq!(values, expected);
        writeln!(
            proof,
            "def c{j} : Selected.Choice := {graph}
theorem checked{j} : c{j}.check = true := by decide +kernel
theorem least{j} {{n : Nat}} (input pre output : Row n)
    (reachable : ∀ p ∈ [{x:?},{y:?}], input (raw (key p))) :
    c{j}.Covers input pre output ↔ ∀ o, join (c{j}.family.output input) pre o → output o :=
  c{j}.principal checked{j} (by decide +kernel) [{x:?},{y:?}] (by decide +kernel)
    input pre output reachable
theorem run{j} {{n : Nat}} (input pre : Row n) (test : Trace n Bool) (arg : Trace n Nat)
    (h : StateRows.safe pre test) (t : StateRows.safe input arg) :
    StateRows.safe (join (c{j}.family.output input) pre)
      (test.bind fun v => (c{j}.select v).interpret arg) :=
  c{j}.execution checked{j} input pre test h arg t
theorem answers{j} : observe c{j} (key {x:?}) (key {y:?}) (key {z:?}) = some {values:?} := by rfl
#print axioms least{j}
#print axioms run{j}
#print axioms answers{j}"
        )
        .unwrap();
    }
    named(prelude, proof);
    stages(prelude, proof);
    proof.push_str(r#"example : ({c1 with family := {c1.family with emitted := []}}).check = false := by decide +kernel
example : ({c1 with yes := {c1.yes with allowed := []}}).check = false := by decide +kernel
example : ({c1 with family := {c1.family with starts := []}}).check = false := by decide +kernel
end SelectionChecks
"#);
}

// A later named field performs the first request. Both responses
// resume the very same continuation, each with its own permission.
fn named(prelude: &Prelude, proof: &mut String) {
    for (i, (choice, expected)) in [("if on: ha else: id", 410), ("if on: id else: ha", 1004)]
        .into_iter()
        .enumerate()
    {
        let src = format!(
            "act a:
    our get: () -> int
act sel:
    our pick: () -> bool
my ha(x:[a] _) = catch x: a::get(), k -> ha(k 4)
my id x=x
our h {{on=true}}={choice}
our ra ()=a::get()
our choose ()=sel::pick()
our g ()=h(a::get(), on=sel::pick())
my outside(x:[a] _)=catch x: a::get(),k -> k 10
my both(x:[sel] _)=catch x: sel::pick(),k -> k true * 100 + k false
both (outside (g ()))"
        );
        let script = prelude.compile_script(src.as_str().into()).unwrap();
        let schemes = script.schemes();
        assert_eq!(
            schemes[0].1.to_string(),
            "{on?: bool} -> 'a ['e[a, 'e]] -> ['e] 'a"
        );
        assert_eq!(schemes[3].1.to_string(), "() -> [a, sel] int");
        let graph = schemes[0]
            .1
            .branches_report
            .as_deref()
            .expect("named selector");
        let row = |j: usize| {
            schemes[j]
                .1
                .activate(&[], &[Row::new()])
                .unwrap()
                .steps
                .remove(0)
        };
        let key = |r: &Row| {
            assert_eq!(r.len(), 1);
            let k = r.iter().next().unwrap();
            (k.parent, k.op)
        };
        let (get, pick) = (row(1), row(2));
        assert_eq!(row(3), &get | &pick);
        let (a, s) = (key(&get), key(&pick));
        let roots = script.run(&mut Vec::new(), 256).unwrap();
        assert_eq!(roots, [expected.to_string()]);
        let value = roots[0].parse::<u64>().unwrap();
        let display = schemes[0].1.display_witness().expect("selected rows");
        // A known field wins over the Index role. Its argument must
        // run under the permission selected by each resumption.
        for read in ["r[a::get()]", "r.index (a::get())"] {
            let via_record = src.replace(
                "h(a::get(), on=sel::pick())",
                &format!("{{my r={{index:h({{on:sel::pick(),}}),}};{read}}}"),
            );
            let other = prelude.compile_script(via_record.into()).unwrap();
            let h = &other.schemes()[0].1;
            assert_eq!(h.branches_report.as_deref(), Some(graph));
            assert_eq!(h.display_witness().as_deref(), Some(display.as_str()));
            assert_eq!(other.schemes()[3].1.to_string(), "() -> [a, sel] int");
            assert_eq!(other.run(&mut Vec::new(), 256).unwrap(), roots);
        }
        writeln!(
            proof,
            "def named{i} : Selected.Choice := {graph}
def display{i} : Display.Report := {display}
theorem layout{i} : display{i}.check = true := by decide +kernel
example : display{i}.compact = true := by decide +kernel
theorem namedChecked{i} : named{i}.check = true := by decide +kernel
theorem displayed{i} {{n : Nat}} (r pre output : Row n) :
    named{i}.Covers r pre output ↔ ∀ x,
      join (display{i}.read (Display.Report.paths named{i} r)
        ⟨named{i}.family.inputs.map Shared.Input.src,[\"'e\"]⟩) pre x → output x :=
  display{i}.principal layout{i} named{i} namedChecked{i} (by decide +kernel) rfl _
    (by decide +kernel) rfl r pre output
#print axioms displayed{i}
theorem namedRow{i} {{n : Nat}} (r : Row n) (x : Mark n) :
    named{i}.family.output r x ↔ r x :=
  named{i}.unchanged namedChecked{i} (by decide +kernel) rfl r x
theorem namedLeast{i} {{n : Nat}} (r pre output : Row n) :
    named{i}.Covers r pre output ↔ ∀ x, join r pre x → output x :=
  named{i}.mixed namedChecked{i} (by decide +kernel) rfl r pre output
theorem namedSafe{i} {{n : Nat}} (r pre : Row n) (test : Trace n Bool) (arg : Trace n Nat)
    (hs : StateRows.safe pre test) (ha : StateRows.safe r arg) :
    StateRows.safe (join r pre) (test.bind fun v => (named{i}.select v).interpret arg) :=
  Trace.Fits.mono (named{i}.execution namedChecked{i} r pre test hs arg ha)
    (fun x h => Or.imp (namedRow{i} r x).mp id h) (fun _ => id)
theorem namedAnswer{i} : observeBoth named{i} (key {a:?}) (key {s:?}) = some {value} := by rfl
#print axioms namedChecked{i}
#print axioms namedRow{i}
#print axioms namedLeast{i}
#print axioms namedSafe{i}
#print axioms namedAnswer{i}"
        )
        .unwrap();
    }
}

fn stages(prelude: &Prelude, proof: &mut String) {
    for (i, (f, g)) in [
        ("ha x", "hb x"),
        ("{my y=ha x; \\n -> y}", "\\n -> hb x"),
        ("\\n -> ha x", "{my y=hb x; \\n -> y}"),
    ]
    .into_iter()
    .enumerate()
    {
        let src = format!(
            "act a:
    our get: () -> int
act b:
    our get: () -> int
my ha(x:[a] _)=catch x: a::get(), k -> ha (k 4)
my hb(x:[b] _)=catch x: b::get(), k -> hb (k 5)
my f(x:[a] _)={f}
my g(x:[b] _)={g}
our h c=if c: f else: g"
        );
        let script = prelude
            .compile_script(src.as_str().into())
            .unwrap_or_else(|e| panic!("{src}: {e:?}"));
        let scheme = &script.schemes()[0].1;
        let display = scheme
            .display_witness()
            .unwrap_or_else(|| panic!("{src}: {scheme:?}"));
        let can_merge = i == 0;
        writeln!(
            proof,
            "def stages{i} : Display.Report := {display}
theorem validStages{i} : stages{i}.check = true := by decide +kernel
example : stages{i}.compact = true := by decide +kernel
example : ({{ labels := stages{i}.labels.map fun p => (p.1, \"'e\")
             sites := stages{i}.sites.map fun s => ⟨s.ports,[\"'e\"]⟩ }} : Display.Report).check =
    {can_merge} := by decide +kernel
theorem visible{i} {{n : Nat}} (s : Display.Site) (m : s ∈ stages{i}.sites)
    (r : Nat → Row n) (x : Mark n) :
    stages{i}.read r s x ↔ ∃ j ∈ s.ports, r j x :=
  stages{i}.exact validStages{i} s m r x
#print axioms visible{i}"
        )
        .unwrap();
    }
}

const OBSERVER: &str = r#"namespace SelectionChecks
open Fresh.Effect
def observeBoth (c : Selected.Choice) (a sel : Key) : Option Nat := do
  let test : Trace 0 Bool := .ask (raw sel) 0 fun n => .ret (n == 1)
  let arg : Trace 0 Nat := .ask (raw a) 0 .ret
  let run := test.bind fun v => (c.select v).interpret arg
  let .ask op _ k := run | none
  guard (op = raw sel)
  let answer (v : Nat) : Option Nat := do
    match k v with
    | .ret x => some x
    | .ask next _ resume =>
      guard (next = raw a)
      let .ret x := resume 10 | none
      return x
  return (← answer 1) * 100 + (← answer 0)
def outside (a b log : Key) : Trace 0 Nat → Option Nat
  | .ret v => some v
  | .ask op _ resume =>
    if op = raw a then outside a b log (resume 10)
    else if op = raw b then outside a b log (resume 20)
    else if op = raw log then outside a b log (resume 30)
    else none
def observe (c : Selected.Choice) (a b log : Key) : Option (List Nat) := do
  let run (flag : Bool) (k : Key) :=
    outside a b log ((c.select flag).interpret
      (.ask (raw k) 0 fun x => .ask (raw k) 0 fun y => .ret (x+y)))
  return [← run true a, ← run true b, ← run false a, ← run false b]
"#;
