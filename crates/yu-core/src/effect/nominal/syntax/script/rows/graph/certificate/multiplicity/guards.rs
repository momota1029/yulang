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
    let pick = ("my x=choice::pick()", ".pick");
    let again = ("my y=choice::pick()", ".pick");
    let ask = ("say(channel::ask())", ".ask");
    let stop = ("4", ".stop");
    let call = ("k true", ".call");
    let body = ("{say(channel::ask());k true}", ".read");
    let read = ("{say(channel::ask());false}", ".read");
    let resume = ("k false == 0", "(.resume 0)");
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
            vec![(("k false == 1", "(.resume 1)"), call)],
            Some(stop),
            vec![vec![pick, ask]],
        ),
        (
            vec![(read, stop)],
            None,
            vec![vec![pick], vec![pick, again]],
        ),
        (vec![(read, stop)], Some(body), vec![vec![pick]]),
        (
            vec![(("false", "(.bit false)"), body)],
            Some(body),
            vec![vec![pick]],
        ),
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
        let (mut table, mut term) = last.map_or_else(
            || (String::new(), ".miss".to_owned()),
            |(code, op)| {
                (
                    format!("\n    choice::pick(),k -> {code}"),
                    format!("(.total {op})"),
                )
            },
        );
        for ((test, g), (body, b)) in guards.into_iter().rev() {
            table = format!("\n    choice::pick(),k if {test} -> {body}{table}");
            term = format!("(.guard {g} {b} {term})");
        }
        for input in inputs {
            let (code, ops): (Vec<_>, Vec<_>) = input.into_iter().unzip();
            let ops = ops.join(",");
            let src = format!(
                "{prefix}act choice:
    our pick: () -> bool
our handle(a:[choice] _)=catch a:{table}
our work ()=handle({{{};1}})",
                code.join(";")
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
def p{i} : Program := {term}
def ops{i} : List Op := [{ops}]
theorem policy{i} : {multi} = decide (1 < p{i}.table.limit.shots) ∧
    {visits} = r{i}.visit.isSome ∧ verified r{i} = true ∧
    min 2 (Replay.Shots.Effects.Source.picks ops{i}) = entries r{i} ops{i} := by decide +kernel
theorem counts{i} : check r{i}.gates r{i}.steps = true ∧
    limit p{i} ops{i} (entries r{i} ops{i}) = r{i}.count ∧
    r{i}.count = solved r{i}.gates r{i}.steps r{i}.row ∧
    (r{i}.many = true ↔ 2 ≤ r{i}.count) := by decide +kernel
theorem observed{i} : execute p{i} ops{i} 1 7 = some ({replies:?},{root}) := by decide +kernel
theorem safe{i} (read : Nat → Prop) (ok : Accepts (read 1) (read 7) r{i}.count) :
    (∀ y ∈ ({replies:?} : List Nat), read y) ∧ Possible r{i}.gates r{i}.row r{i}.count := by
  rw [counts{i}.2.2.1] at ok
  rw [← counts{i}.2.1]
  exact accepted p{i} ops{i} _ (Nat.le_of_eq policy{i}.2.2.2) _ _ _ counts{i}.1
    (Nat.le_of_eq (counts{i}.2.1.trans counts{i}.2.2.1)) 1 7 read ok _ _ observed{i}
#print axioms MultiplicityChecks.GuardChecks.safe{i}"
            )
            .unwrap();
            i += 1;
        }
    }
    proof.push_str("end GuardChecks\n");
}
