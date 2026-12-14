//! Generate the source and its ordered control projection together. The
//! graph, reply trace and final boolean come from the actual compiler.
use super::*;

pub(super) fn check(prelude: &Prelude, prefix: &str, proof: &mut String) {
    proof.push_str("namespace Ordered\n");
    let ask = ("say (channel::ask())", ".ask");
    let or = ("junction::or()", "(.offer true)");
    let and = ("junction::and()", "(.offer false)");
    let stop = ("junction::ret false", "(.finish false)");
    let done = ("junction::ret true", "(.finish true)");
    for (i, (pieces, answer)) in [
        (vec![or, ask], false),
        (vec![ask, or], false),
        (vec![and, ask], true),
        (vec![or, ask], true),
        (vec![and, ask], false),
        (vec![ask, and, ask], true),
        (vec![or, and, ask], true),
        (vec![or, stop, ask], true),
        (vec![done, ask], false),
    ]
    .into_iter()
    .enumerate()
    {
        let (src, xs): (Vec<_>, Vec<_>) = pieces.into_iter().unzip();
        let body = src.join(";");
        let steps = xs.join(",");
        let src = format!("{prefix}our work ()=if ({{{body};{answer}}}): 1 else: 0");
        let open = prelude.compile_script(src.as_str().into()).unwrap();
        let report = open.schemes()[0]
            .1
            .multiplicity_report
            .as_deref()
            .unwrap_or_else(|| panic!("{src}"));
        let code = prelude
            .compile_script(format!("{src}\nouter(inner(work()))").into())
            .unwrap();
        assert_eq!(
            code.schemes()[0].1.multiplicity_report.as_deref(),
            Some(report)
        );
        let mut out = Vec::new();
        let roots = code.run(&mut out, 128).unwrap();
        let actual = match roots.as_slice() {
            [r] if r == "1" => true,
            [r] if r == "0" => false,
            _ => panic!("{src} {roots:?}"),
        };
        let replies: Vec<u64> = std::str::from_utf8(&out)
            .unwrap()
            .lines()
            .map(|s| s.parse().unwrap())
            .collect();
        writeln!(proof,
            "def r{i} : Report := {report}
def xs{i} : List Replay.Block.Step := [{steps}]
theorem ok{i} : check r{i}.gates r{i}.steps = true := by decide +kernel
theorem same{i} : r{i}.count = solved r{i}.gates r{i}.steps r{i}.row ∧
    (r{i}.many = true ↔ 2 ≤ r{i}.count) ∧
    r{i}.count = min 2 (Replay.charge false (xs{i}.map Replay.Block.stage)) := by decide +kernel
theorem executed{i} : Replay.Block.execute 1 7 {answer} xs{i} = some ({replies:?},{actual}) := by decide +kernel
theorem accepted{i} (read : Nat → Prop) (ok : Accepts (read 1) (read 7) r{i}.count) :
    ∀ v ∈ ({replies:?} : List Nat), read v := by
  rw [same{i}.1] at ok
  exact Replay.Block.accepted r{i}.gates r{i}.steps r{i}.row {answer} xs{i} ok{i}
    (by decide +kernel) 1 7 read ok _ _ executed{i}
#print axioms MultiplicityChecks.Ordered.accepted{i}").unwrap();
    }
    proof.push_str("end Ordered\n");
    last_reply(prelude, proof);
}

// For work the graph is read before instantiation. For run we inspect
// which of the three values can reach the accumulator on return.
fn last_reply(prelude: &Prelude, proof: &mut String) {
    for (i, (early, callback)) in [
        (false, r"\s x -> channel::ask()"),
        (true, r"\s -> {my v=channel::ask(); \x -> v}"),
    ]
    .into_iter()
    .enumerate()
    {
        let src = format!(
            "act channel 'a:
    our ask: () -> 'a
my inner n (a:[channel _] _) = catch a: channel::ask(),k -> k n
my outer x (a:[channel _] _) = catch a: channel::ask(),k -> outer x (k x)
our work {{xs,z}}=xs.fold z ({callback})
our run n x z xs=outer x (inner n (work {{xs,z}}))"
        );
        let open = prelude.compile_script(src.as_str().into()).unwrap();
        let report = open.schemes()[0].1.multiplicity_report.as_deref().unwrap();
        let [inner, outer, seed] = published(&open.schemes()[1].1);
        let code = prelude
            .compile_script(format!("{src}\nrun 1 7 0 []\nrun 1 7 0 [1]\nrun 1 7 0 [1,2]").into())
            .unwrap();
        assert_eq!(
            code.schemes()[0].1.multiplicity_report.as_deref(),
            Some(report)
        );
        assert_eq!(published(&code.schemes()[1].1), [inner, outer, seed]);
        let roots: Vec<u64> = code
            .run(&mut Vec::new(), 128)
            .unwrap()
            .iter()
            .map(|s| s.parse().unwrap())
            .collect();
        writeln!(
            proof,
            "def fold{i} : Report := {report}
theorem result{i} {{α β : Type}} (first later : List α) (live : first ≠ [])
    (z v : α) (item : β) :
    (({seed} = true ∧ v = z) ∨ Client.Published {inner} {outer} first later v) ↔
    ∃ xs : List β, v ∈ Replay.LastReply.run {early} first later z xs := by
  have ok : check fold{i}.gates fold{i}.steps = true := by decide +kernel
  have many : Possible fold{i}.gates fold{i}.row 2 :=
    (Fresh.ScriptSuffix.Multiplicity.exact _ _ ok _ _ (by decide)).mp (by decide +kernel)
  exact Replay.LastReply.projected _ _ ok _ many {early} {seed} {inner} {outer}
    (by decide) (by decide +kernel) (by decide +kernel) first later live z v item
theorem foldRoots{i} :
    fold{i}.count = solved fold{i}.gates fold{i}.steps fold{i}.row ∧ fold{i}.many = true ∧
    ([[], [1], [1,2]] : List (List Nat)).flatMap
      (Replay.LastReply.run {early} [1] [7] 0) = {roots:?} := by decide +kernel
#print axioms MultiplicityChecks.result{i}
#print axioms MultiplicityChecks.foldRoots{i}"
        )
        .unwrap();
    }
}
