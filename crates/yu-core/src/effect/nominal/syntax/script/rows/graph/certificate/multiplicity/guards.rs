//! Match ordered guard dispatch with the scheme of the handler,
//! the count graph of its caller and the replies observed by the VM.
use super::*;

pub(super) fn check(prelude: &Prelude, prefix: &str, proof: &mut String) {
    proof.push_str(
        "namespace GuardChecks
open Replay.Shots.Effects.Guards.Source
open Replay.Shots.Source (Op)
def entries (r : Report) (xs : List Op) :=
  match r.visit with
  | none => min 2 (Replay.Shots.Effects.Source.picks xs)
  | some v => solved v.gates v.steps v.action
def verified (r : Report) :=
  match r.visit with
  | none => true
  | some v => check v.gates v.steps &&
    (v.repeated == decide (2 ≤ solved v.gates v.steps v.action)) &&
    ((r.gates[v.gate]?).map Gate.repeated == some v.repeated)
",
    );
    let pick = "my x=choice::pick()";
    let again = "my y=choice::pick()";
    let ask = "say(channel::ask())";
    let stop = "4";
    let call = "k true";
    let body = "{say(channel::ask());k true}";
    let read = "{say(channel::ask());false}";
    let resume = "k false == 0";
    let mut i = 0;
    for (guards, last, inputs) in [
        (
            vec![(resume, stop)],
            None,
            vec![vec![pick, ask], vec![ask, pick]],
        ),
        (
            vec![(resume, stop)],
            Some(call),
            vec![vec![pick, ask], vec![ask, pick]],
        ),
        (vec![(resume, stop)], Some(stop), vec![vec![pick, ask]]),
        (
            vec![("k false == 1", call)],
            Some(stop),
            vec![vec![pick, ask]],
        ),
        (
            vec![(read, stop)],
            None,
            vec![vec![pick], vec![pick, again]],
        ),
        (vec![(read, stop)], Some(body), vec![vec![pick]]),
        (vec![("false", body)], Some(body), vec![vec![pick]]),
        (
            vec![(read, stop), (read, call)],
            Some(stop),
            vec![vec![pick]],
        ),
        (
            vec![(resume, stop), (resume, stop)],
            Some(stop),
            vec![vec![pick, ask]],
        ),
    ] {
        let mut table = String::new();
        for (test, body) in guards {
            write!(table, "\n    choice::pick(),k if {test} -> {body}").unwrap();
        }
        if let Some(body) = last {
            write!(table, "\n    choice::pick(),k -> {body}").unwrap();
        }
        for input in inputs {
            let src = format!(
                "{prefix}act choice:
    our pick: () -> bool
our handle(a:[choice] _)=catch a:{table}
our work ()=handle({{{};1}})",
                input.join(";")
            );
            let open = prelude.compile_script(src.as_str().into()).unwrap();
            let Ty::Arrow(_, row, _) = &open.schemes()[0].1.ty else {
                panic!("{src}")
            };
            let [(_, grant)] = row.arguments.as_ref() else {
                panic!("{src}")
            };
            let [key] = grant.keys.as_ref() else {
                panic!("{src}")
            };
            let source = open.schemes()[1]
                .1
                .guard_syntax
                .as_deref()
                .unwrap_or_else(|| panic!("missing guard syntax: {src}"));
            let GuardSyntax {
                pick,
                ask,
                clauses,
                ops,
            } = source;
            assert_eq!(key, pick);
            let multi = row.replay.as_ref().is_some_and(|p| p.multi.contains(key));
            let visits = row.replay.as_ref().is_some_and(|p| p.enter.contains(key));
            let r = open.schemes()[1]
                .1
                .multiplicity_report
                .as_deref()
                .unwrap_or_else(|| panic!("{src}"));
            let code = prelude
                .compile_script(
                    format!(
                        "{src}
my more(x:[choice] _)=catch x: choice::pick(),k -> more(k true)
outer(inner(more(work())))"
                    )
                    .into(),
                )
                .unwrap();
            assert_eq!(code.schemes()[1].1.multiplicity_report.as_deref(), Some(r));
            assert_eq!(code.schemes()[1].1.guard_syntax.as_deref(), Some(source));
            let mut out = Vec::new();
            let roots = code.run(&mut out, 256).unwrap();
            assert_eq!(roots.len(), 1);
            let root = roots[0].parse::<u64>().unwrap();
            let replies: Vec<u64> = std::str::from_utf8(&out)
                .unwrap()
                .lines()
                .map(|s| s.parse().unwrap())
                .collect();
            writeln!(
                proof,
                "def r{i} : Report := {r}
def cs{i} : Syntax.Clauses := [{clauses}]
def p{i} : Program := Syntax.compile cs{i}
theorem keys{i} : r{i}.operation = {ask:?} ∧ ({pick:?} : Nat × Nat) = {key:?} ∧
    r{i}.operation ≠ {key:?} := by decide +kernel
def ops{i} : List Op := [{ops}]
theorem policy{i} : {multi} = decide (1 < p{i}.table.limit.shots) ∧
    {visits} = r{i}.visit.isSome ∧ verified r{i} = true ∧
    min 2 (Replay.Shots.Effects.Source.picks ops{i}) = entries r{i} ops{i} := by decide +kernel
theorem counts{i} : check r{i}.gates r{i}.steps = true ∧
    limit p{i} ops{i} (entries r{i} ops{i}) = r{i}.count ∧
    r{i}.count = solved r{i}.gates r{i}.steps r{i}.row ∧
    (r{i}.many = true ↔ 2 ≤ r{i}.count) := by decide +kernel
theorem observed{i} : Syntax.evaluate cs{i} ops{i} 1 7 = some ({replies:?},{root}) := by decide +kernel
theorem safe{i} (read : Nat → Prop) (ok : Accepts (read 1) (read 7) r{i}.count) :
    (∀ y ∈ ({replies:?} : List Nat), read y) ∧ Possible r{i}.gates r{i}.row r{i}.count := by
  rw [counts{i}.2.2.1] at ok
  rw [← counts{i}.2.1]
  exact Syntax.accepted cs{i} ops{i} _ (Nat.le_of_eq policy{i}.2.2.2) _ _ _ counts{i}.1
    (Nat.le_of_eq (counts{i}.2.1.trans counts{i}.2.2.1)) 1 7 read ok _ _ observed{i}
#print axioms MultiplicityChecks.GuardChecks.safe{i}"
            )
            .unwrap();
            i += 1;
        }
    }
    proof.push_str("end GuardChecks\n");
}

#[test]
fn guard_syntax_requires_the_actual_operation_continuation_and_observer() {
    let prelude = Prelude::standard().unwrap();
    let src = "act channel 'a:
    our ask: () -> 'a
act choice:
    our pick: () -> bool
    our other: () -> bool
my relay x=say x
my handle(a:[choice] _)=catch a:
    choice::pick(),resume if resume false == 0 -> 4
    choice::pick(),proceed -> proceed true
our work ()=handle({my x=choice::pick();say(channel::ask());1})";
    let inspect = |s: &str| {
        let script = prelude
            .compile_script(s.into())
            .unwrap_or_else(|e| panic!("{s}: {e:?}"));
        let scheme = &script.schemes()[0].1;
        assert!(scheme.multiplicity_report.is_some(), "{s}");
        scheme.guard_syntax.is_some()
    };
    assert!(inspect(src));
    for (from, to) in [
        ("resume false", "resume true"),
        ("proceed true", "proceed false"),
        // The body parses next as a nullfix operator.
        ("proceed", "next"),
        ("x=choice::pick()", "x=choice::other()"),
        ("say(channel", "relay(channel"),
        (";1})", ";2})"),
    ] {
        assert!(!inspect(&src.replace(from, to)), "{to}");
    }
}
