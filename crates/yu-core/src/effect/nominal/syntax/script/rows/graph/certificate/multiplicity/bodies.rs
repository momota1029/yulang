//! Read both rows of a reinstalled handler. The entry counter and
//! the external request counter have different seeds on the same graph.
use super::*;

pub(super) fn check(prelude: &Prelude, prefix: &str, proof: &mut String) {
    proof.push_str("namespace Bodies\nopen Replay.Shots.Source Replay.Shots.Effects\n");
    let pick = ("my x=choice::pick()", ".pick");
    let another = ("my y=choice::pick()", ".pick");
    let ask = ("say(channel::ask())", ".ask");
    let mut i = 0;
    for (arm, plan) in [
        ("handle(k true)", "⟨true,none⟩"),
        ("handle(k true) + handle(k false)", "⟨true,some true⟩"),
    ] {
        for body in [
            vec![],
            vec![pick],
            vec![pick, another],
            vec![ask, pick],
            vec![pick, ask],
        ] {
            let (text, ops): (Vec<_>, Vec<_>) = body.into_iter().unzip();
            let ops = ops.join(",");
            let body = text.into_iter().chain(["1"]).collect::<Vec<_>>().join(";");
            let src = format!(
                "{prefix}act choice:
    our pick: () -> bool
my handle (a:[choice] _) = catch a: choice::pick(),k -> {{say(channel::ask());{arm}}}
our work ()=handle({{{body}}})"
            );
            let open = prelude.compile_script(src.as_str().into()).unwrap();
            let r = open.schemes()[0]
                .1
                .multiplicity_report
                .as_deref()
                .unwrap_or_else(|| panic!("{src}"));
            assert!(r.contains("some ⟨"), "{src} {r}");
            let code = prelude
                .compile_script(format!("{src}\nouter(inner(work()))").into())
                .unwrap();
            assert_eq!(code.schemes()[0].1.multiplicity_report.as_deref(), Some(r));
            let mut out = Vec::new();
            let roots = code.run(&mut out, 128).unwrap();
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
def v{i} := r{i}.visit.getD ⟨[],[],0,0,false⟩
def arm{i} : Arm := {plan}
def ops{i} : List Op := [{ops}]
def entries{i} := solved v{i}.gates v{i}.steps v{i}.action
theorem visit{i} : check v{i}.gates v{i}.steps = true ∧
    min 2 (Source.picks ops{i}) = entries{i} ∧
    (v{i}.repeated = true ↔ 2 ≤ entries{i}) ∧
    (r{i}.gates[v{i}.gate]?).map Gate.repeated = some v{i}.repeated := by decide +kernel
theorem solved{i} : check r{i}.gates r{i}.steps = true ∧
    r{i}.count = solved r{i}.gates r{i}.steps r{i}.row ∧
    (r{i}.many = true ↔ 2 ≤ r{i}.count) ∧
    r{i}.count = min 2 (Replay.charge false (ops{i}.map (stage arm{i})) +
      bill (Source.reading arm{i}).reinstall entries{i} 1) := by decide +kernel
theorem observed{i} : Source.execute arm{i} ops{i} 1 7 = some ({replies:?}, {root}) := by decide +kernel
theorem safe{i} (read : Nat → Prop) (ok : Accepts (read 1) (read 7) r{i}.count) :
    ∀ y ∈ ({replies:?} : List Nat), read y := by
  rw [solved{i}.2.1] at ok
  exact Source.accepted _ _ _ _ v{i}.action r{i}.row arm{i} ops{i} visit{i}.1 solved{i}.1
    (Nat.le_of_eq visit{i}.2.1) (Nat.le_of_eq (solved{i}.2.2.2.symm.trans solved{i}.2.1))
    1 7 read ok _ _ observed{i}
#print axioms MultiplicityChecks.Bodies.safe{i}"
            ).unwrap();
            i += 1;
        }
    }
    proof.push_str("end Bodies\n");
}
