//! Compare the same saved-shot policy expressed by a local function,
//! an act method and a dot. The FIFO probe distinguishes the oldest
//! suspended branch (6) from the most recent one (5).
use super::*;
use crate::effect::infer::Row;
use std::fmt::Write;

const LOCAL: &str = "act decide:
    our fork: () -> bool
    our fail: () -> never
our first(x: [decide] _) = explore(x, []) with:
    our explore(job: [decide] _, pending) = catch job:
        decide::fork(), step -> explore(step true, pending + [step])
        decide::fail(), _ -> case pending:
            [] -> opt::nil
            [go, ..others] -> explore(go false, others)
        v -> opt::just v";

fn option(value: &str) -> String {
    if value == "opt::nil" {
        return "none".into();
    }
    let x: u64 = value.strip_prefix("opt::just ").unwrap().parse().unwrap();
    format!("(some {x})")
}

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    for (i, (defs, family, pick, fail)) in [
        (LOCAL, "decide", "fork", "fail"),
        (
            "our first (x:[nondet] _) = nondet::once x",
            "nondet",
            "branch",
            "reject",
        ),
        (
            "our first (x:[nondet] _) = x.once",
            "nondet",
            "branch",
            "reject",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let pick = format!("{family}::{pick}()");
        let fail = format!("{family}::{fail}()");
        let mut src = format!("{defs}\nour pick () = {pick}\nour fail () = {fail}");
        let no = || (fail.clone(), ".reject".to_string());
        let val = |x: u64| (x.to_string(), format!("(.value {x})"));
        let fork = |(a, x): (String, String), (b, y): (String, String)| {
            (
                format!("(if {pick}: {a} else: {b})"),
                format!("(.branch {x} {y})"),
            )
        };
        let cases = [
            fork(fork(no(), val(5)), val(6)),
            fork(no(), no()),
            fork(no(), val(2)),
        ];
        for (arg, _) in &cases {
            write!(src, "\nfirst {arg}").unwrap();
        }
        let script = prelude.compile_script(src.into()).unwrap();
        let schemes = script.schemes();
        assert_eq!(
            schemes[0].1.to_string(),
            format!("'a [{family}, 'r] -> ['r] opt 'a")
        );
        let op = |i: usize| {
            let row = schemes[i]
                .1
                .activate(&[], &[Row::new()])
                .unwrap()
                .steps
                .remove(0);
            assert_eq!(row.len(), 1);
            let mark = row.into_iter().next().unwrap();
            (mark.parent, mark.op)
        };
        let (a, b) = (op(1), op(2));
        let graph = schemes[0].1.collector_report.as_ref().unwrap();
        let roots = script.run(&mut Vec::new(), 128).unwrap();
        assert_eq!(roots, ["opt::just 6", "opt::nil", "opt::just 2"]);
        writeln!(
            proof,
            "namespace Saved{i}
def g : Report := {graph}
def ops : Collect.Ops := ⟨key {a:?},key {b:?},by decide⟩
theorem valid : g.checksCollector ops = true := by decide +kernel
example : ({{g with values := []}}).check = false := by decide +kernel
example : ({{g with rows := (g.action,g.result,[]) :: g.rows}}).check = false := by decide +kernel
theorem correct {{n : Nat}} {{α : Type}} (input target : Fresh.Effect.Row n)
    (P Q : α → Prop) (w : ∃ a, P a) :
    ((∀ o, g.forced input o → target o) ∧ g.elements P Q) ↔
      ∀ t : Fresh.Effect.Trace n α, t.Fits input P → ∀ d,
        Once.Fits ops target Q d (Once.start ops g.mask t) :=
  Once.execution ops input target g valid P Q w
#print axioms correct
theorem contract {{n : Nat}} {{α : Type}} (input target : Fresh.Effect.Row n)
    (P Q : α → Prop) (dummy : α) :
    ((∀ o, g.forced input o → target o) ∧ g.elements P Q) ↔
      ∀ t : Fresh.Effect.Trace n α, Once.Action ops input P t → ∀ d,
        Once.Fits ops target Q d (Once.start ops g.mask t) :=
  Once.handling ops input target g valid P Q dummy
#print axioms contract
#print axioms valid"
        )
        .unwrap();
        for (j, ((_, path), value)) in cases.iter().zip(roots).enumerate() {
            let actual = option(&value);
            writeln!(
                proof,
                "def path{j} : Tree := {path}
theorem answer{j} : Once.start ops g.mask (path{j}.action (n := 0) ops) =
    .done {actual} := by
  have p : admit g.mask (Fresh.Effect.raw (n := 0) ops.pick) =
      Fresh.Effect.raw ops.pick := by decide +kernel
  have q : admit g.mask (Fresh.Effect.raw (n := 0) ops.reject) =
      Fresh.Effect.raw ops.reject := by decide +kernel
  have ne : Fresh.Effect.raw (n := 1) ops.reject ≠ Fresh.Effect.raw ops.pick :=
    fun e => ops.distinct (congrArg Fresh.Effect.Mark.key e.symm)
  rw [Once.start,Fresh.ScriptQueue.exact]
  simp [path{j},Tree.action,Collect.moveMarks,Collect.search,p,q,ne,
    Fresh.ScriptQueue.once,Fresh.ScriptQueue.Queue.view]
#print axioms answer{j}"
            )
            .unwrap();
        }
        writeln!(proof, "end Saved{i}").unwrap();
    }
    let mut src = "our front (xs:[nondet] _) = (each xs).once".to_string();
    let cases: &[&[u64]] = &[&[], &[9], &[1, 2, 1], &[5, 4, 3]];
    for xs in cases {
        write!(src, "\nfront {xs:?}").unwrap();
    }
    let script = prelude.compile_script(src.into()).unwrap();
    let s = &script.schemes()[0].1;
    assert_eq!(
        s.to_string(),
        "'a [nondet, 'r] -> ['r] opt 'b where 'a: Fold(item = 'b)"
    );
    let data = s.collector_report.as_ref().unwrap();
    let roots = script.run(&mut Vec::new(), 128).unwrap();
    assert_eq!(roots.len(), cases.len());
    writeln!(
        proof,
        "def front : Each.Iteration := {data}
theorem frontOK : front.check choices = true := by decide +kernel
theorem firstItem {{n : Nat}} (input target : Fresh.Effect.Row n) (P Q : Nat → Prop) :
    ((∀ o, front.forced input o → target o) ∧ front.graph.elements P Q) ↔
      ∀ t : Fresh.Effect.Trace n (List Nat), t.Fits input (Collect.items P) → ∀ d,
        Once.Fits choices target Q d (Once.start choices front.graph.mask
          (t.bind fun xs => Each.sub exitKey (Each.loop exitKey choices xs))) :=
  Once.iteration choices input target exitKey front frontOK (by decide) (by decide) P Q
#print axioms frontOK
#print axioms firstItem"
    )
    .unwrap();
    for (i, (xs, value)) in cases.iter().zip(roots).enumerate() {
        let actual = option(&value);
        writeln!(
            proof,
            "theorem first{i} : Once.start choices front.graph.mask
    (Each.sub exitKey (Each.loop (n := 0) exitKey choices {xs:?})) = .done {actual} :=
  Once.first choices exitKey front frontOK (by decide) (by decide) {xs:?}
#print axioms first{i}"
        )
        .unwrap();
    }
}
