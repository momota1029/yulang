//! Check open integer method bodies and actual VM argument moves.
//! Use the VM answer as the RHS of a separate kernel computation.
use super::*;
use crate::effect::nominal::syntax::script::Flow;
use crate::recursive::branch::{Step, handlers::Op};
use std::fmt::Write;

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str(
        "
namespace RecursiveChecks
open Fresh Fresh.Effect MethodRecursion RecursiveMember
def observe (t : Trace 0 (Option Int)) : Option Int :=
  match t with
  | .ret z => z
  | .ask _ _ _ => none

def twice (op : Key) (t : Trace 0 (Option Int)) := observe (replay op 4 5 t)
",
    );
    let cases = [
        (
            "role Step 'c 'k:
    type value
    our c.walk: 'k -> value
struct counter {n:int} with:
    impl Step int:
        type value=int
        our p.walk i=if i == 0: p.n else: p.walk (i - 1)
our go c i=c.walk i
go (counter {n:7}) 3",
            3,
            7,
        ),
        (
            "role Step 'c 'k:
    type value
    our c.walk: 'k -> value
struct counter {n:int} with:
    impl Step int:
        type value=int
        our p.walk i=if i == 0: p.n else: p.walk (i - 1) + i
our go c i=c.walk i
go (counter {n:7}) 3",
            3,
            13,
        ),
        (
            "role Step 'c 'k:
    type value
    our c.walk: 'k -> value
    our c.step: 'k -> value
struct counter {n:int} with:
    impl Step int:
        type value=int
        our p.walk i=if i == 0: p.n else: p.step (i - 1)
        our p.step i=if i == 0: p.n + 1 else: p.walk (i - 1)
our go c i=c.walk i
go (counter {n:7}) 13",
            13,
            8,
        ),
        (
            "act ask:
    our get: () -> int
role Step 'c 'k:
    type value
    type effects
    our c.walk: 'k -> [effects] value
struct counter {n:int} with:
    impl Step int:
        type value=int
        type effects=[ask]
        our p.walk i=if i == 0: ask::get() else: p.walk (i - 1) + i
our go c i=c.walk i
our work (n:int)=go (counter {n:7}) n
catch work 5: ask::get(),k -> k 4 + k 5",
            5,
            39,
        ),
    ];
    for (i, (source, n, expected)) in cases.into_iter().enumerate() {
        let script = prelude.compile_script(source.into()).unwrap();
        let table = script
            .recursive_report
            .as_deref()
            .expect("recursive member");
        let result = script.run(&mut Vec::new(), 128).unwrap();
        let answer = result[0].parse::<i64>().unwrap();
        assert_eq!(answer, expected);
        let observer = if i == 3 { "twice get" } else { "observe" };
        if i == 3 {
            proof.push_str("def get : Key := ");
            let row = script
                .schemes()
                .iter()
                .find(|(name, _)| name == "work")
                .unwrap()
                .1
                .activate(&[], &[Default::default()])
                .unwrap()
                .steps
                .remove(0);
            assert_eq!(row.len(), 1);
            let k = row.iter().next().unwrap();
            writeln!(proof, "⟨{},{}⟩", k.parent, k.op).unwrap();
        }
        writeln!(
            proof,
            "
def table{i} : Table := {table}
theorem valid{i} : valid table{i} = true := by decide +kernel
theorem safe{i} (w depth : Nat) :
    Conforms (contract table{i} (n := w)) (run (program table{i}) depth) :=
  RecursiveMember.safe table{i} valid{i} depth
theorem vm{i} : {observer} (run (program table{i}) {depth} 0 (7,{n})) = some {answer} :=
  by decide +kernel
#print axioms safe{i}
#print axioms vm{i}",
            depth = n + 1
        )
        .unwrap();
        let Flow::Control { steps, publish } = &script.flow else {
            panic!("control steps")
        };
        let mut count = 0;
        for (pc, step) in steps.iter().enumerate() {
            let (first, limit, args) = match step {
                Step::Handler(op) if let Op::Invoke(call) = op.as_ref() => {
                    let Step::Handler(entry) = &steps[call.owner] else {
                        panic!("call owner")
                    };
                    let Op::Enter(code) = entry.as_ref() else {
                        panic!("call frame")
                    };
                    assert_eq!(call.args.len(), 2);
                    (code.first, code.body_end, call.args.clone())
                }
                Step::Jump(target) if *target < pc => {
                    let mut moves = steps[..pc]
                        .iter()
                        .rev()
                        .map_while(|s| match s {
                            Step::Set { to, from } => Some((*to, *from)),
                            _ => None,
                        })
                        .collect::<Vec<_>>();
                    moves.reverse();
                    assert_eq!(moves.len(), 1);
                    assert_ne!(moves[0].0, moves[0].1);
                    let [.., Step::Eval(first), Step::Eval(second), Step::Jump(entry)] =
                        &steps[..*target]
                    else {
                        panic!("parameter slots")
                    };
                    assert_eq!(entry, target);
                    assert_eq!(*second, first + 1);
                    let first = *first;
                    assert!((first..=first + 1).contains(&moves[0].0));
                    (first, publish.len(), moves)
                }
                _ => continue,
            };
            count += 1;
            writeln!(
                proof,
                "
def frame{i}_{pc} : Frame := ⟨{first},{limit},{args:?}⟩
theorem moves{i}_{pc} : frame{i}_{pc}.check = true := by decide +kernel
theorem transfer{i}_{pc} {{A : Type}} (caller : ScriptHandler.Cells A) (blank : A) :
    let f := frame{i}_{pc}
    let tail := ScriptTail.transfer caller f.args
    let fresh := ScriptCall.invoke f.owns blank caller f.args
    ∀ a b, (a,b) ∈ f.args → tail a = caller b ∧ fresh a = tail a :=
  (Frame.agree _ moves{i}_{pc} caller blank).1
#print axioms transfer{i}_{pc}"
            )
            .unwrap();
        }
        assert_eq!(count, 1);
    }
    proof.push_str(
        "
theorem missing : valid (table3.map fun m => { m with declared := [] }) = false :=
  by decide +kernel
#print axioms missing
theorem all_replays (w : Nat) (receiver : Int) (m depth a b : Nat) (ok : m < depth) :
    replay get a b (run (program table3) depth 0 (receiver,m) (n := w)) =
      .ret (some (((a : Int) + triangular m) + (b + triangular m))) :=
  sum_replay get receiver m depth a b ok
theorem all_forwarded {w : Nat} (receiver : Int) (m depth a b : Nat) (ok : m < depth)
    (site : Fin w) (mask : Permission) (hidden : mask.allows get = false) :
    let q := enter root site mask
    replay get a b ((run (program table3) depth 0 (receiver,m)).map root q id) =
      .ask (move root q (raw get)) 0 (fun x => .ret (some ((x : Int) + triangular m))) :=
  sum_forward get receiver m depth a b ok site mask hidden
#print axioms all_replays
#print axioms all_forwarded
end RecursiveChecks\n",
    );
}
