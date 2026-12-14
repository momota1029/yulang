//! §5.3. Read the open graph first. Then use the VM's actual replies
//! and sum as the observation to check against the shallow semantics.
use super::*;

pub(super) fn check(prelude: &Prelude, prefix: &str, proof: &mut String) {
    proof.push_str("namespace Shots\nopen Replay.Shots.Source\n");
    let ask = ("say(channel::ask())", ".ask");
    let pick = ("my b=choice::pick()", ".pick");
    let mut i = 0;
    for (arm, plan) in [
        ("k true", "⟨false,none⟩"),
        ("handle(k true)", "⟨true,none⟩"),
        ("k true + k false", "⟨false,some false⟩"),
        ("handle(k true) + handle(k false)", "⟨true,some true⟩"),
        ("k true + handle(k false)", "⟨false,some true⟩"),
        ("handle(k true) + k false", "⟨true,some false⟩"),
    ] {
        for body in [vec![ask, pick], vec![pick, ask], vec![ask]] {
            let (text, ops): (Vec<_>, Vec<_>) = body.into_iter().unzip();
            let ops = ops.join(",");
            let source = format!(
                "{prefix}act choice:
    our pick: () -> bool
my handle (a:[choice] _) = catch a: choice::pick(),k -> {arm}
our work ()=handle({{{}; 1}})",
                text.join(";")
            );
            let open = prelude.compile_script(source.as_str().into()).unwrap();
            let r = open.schemes()[0]
                .1
                .multiplicity_report
                .as_deref()
                .unwrap_or_else(|| panic!("{source}"));
            let code = prelude
                .compile_script(format!("{source}\nouter(inner(work()))").into())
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
def arm{i} : Arm := {plan}
def ops{i} : List Op := [{ops}]
theorem solved{i} : check r{i}.gates r{i}.steps = true ∧
    r{i}.count = solved r{i}.gates r{i}.steps r{i}.row ∧
    (r{i}.many = true ↔ 2 ≤ r{i}.count) ∧
    r{i}.count = min 2 (Replay.charge false (ops{i}.map (stage arm{i}))) := by decide +kernel
theorem observed{i} : Replay.Shots.Source.execute arm{i} ops{i} 1 7 =
    some ({replies:?}, {root}) := by decide +kernel
theorem safe{i} (read : Nat → Prop) (ok : Accepts (read 1) (read 7) r{i}.count) :
    ∀ y ∈ ({replies:?} : List Nat), read y := by
  rw [solved{i}.2.1] at ok
  exact Replay.Shots.Source.accepted _ _ r{i}.row arm{i} ops{i} solved{i}.1
    (by decide +kernel) 1 7 read ok _ _ observed{i}
#print axioms MultiplicityChecks.Shots.safe{i}"
            )
            .unwrap();
            i += 1;
        }
    }
    proof.push_str("end Shots\n");
}
