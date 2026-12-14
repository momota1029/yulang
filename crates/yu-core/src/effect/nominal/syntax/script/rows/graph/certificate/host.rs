//! Project the two console sends and the bare resumes of a flat arm.
//! The source payloads 7 and 8 denote the lines "7\n" and "8\n".
use super::*;
use crate::effect::{infer::Row, nominal::syntax::script::Flow};
use crate::recursive::branch::{Step, handlers::Op};
use std::fmt::Write;
mod choice;

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str(
        r#"namespace HostChecks
open Fresh.Effect Fresh.ScriptHost
def repeatK : Nat → (Nat → Trace 1 Unit) → Trace 1 Unit
  | 0, _ => .ret ()
  | n+1, k => (k 0).bind (fun _ => repeatK n k)
"#,
    );
    for (i, (param, action, arg, body)) in [
        ("(x:[out] _)", "x", "(write ())", "()"),
        ("(x:[out] _)", "x", "(write ())", "k ()"),
        ("(x:[out] _)", "x", "(write ())", "{k ();k ()}"),
        ("f", "f()", "write", "()"),
        ("(f: _ -> [out] _)", "f()", "write", "()"),
    ]
    .into_iter()
    .enumerate()
    {
        let src = format!(
            "our write ()={{say 7;say 8}}
our relay {param}=catch {action}: out::write s,k -> {body}
our main ()=relay {arg}
main ()"
        );
        let script = prelude.compile_script(src.into()).unwrap();
        let schemes = script.schemes();
        let row = |i: usize| {
            schemes[i]
                .1
                .activate(&[], &[Row::new()])
                .unwrap()
                .steps
                .remove(0)
        };
        let input = row(0);
        assert_eq!(input.len(), 1);
        let mark = input.iter().next().unwrap();
        let (parent, op) = (mark.parent, mark.op);
        let relay = &schemes[1].1;
        let active = if action == "x" {
            relay.activate(&[], std::slice::from_ref(&input))
        } else {
            relay.activate(std::slice::from_ref(&input), &[Row::new()])
        }
        .unwrap();
        let output = row(2);
        assert_eq!(active.steps, std::slice::from_ref(&output));
        assert!(output.is_subset(&input));
        let escapes = !output.is_empty();
        let Flow::Control { steps, .. } = &script.flow else {
            panic!("no control")
        };
        let mut owner = None;
        let mut sends = Vec::new();
        let mut resumes = 0;
        for (pc, step) in steps.iter().enumerate() {
            let Step::Handler(instruction) = step else {
                continue;
            };
            match instruction.as_ref() {
                Op::Enter(code) => {
                    assert!(owner.is_none());
                    assert_eq!(code.clauses.len(), 1);
                    owner = Some((pc, code.clauses[0].operation));
                }
                Op::Perform(q) => {
                    let (frame, id) = owner.unwrap();
                    assert!(q.write && q.operation == id && q.reply.is_none());
                    sends.push(usize::from(q.hidden.contains(&frame)));
                }
                Op::Resume {
                    owner: frame, wrap, ..
                } => {
                    assert!(!wrap && owner.unwrap().0 == *frame);
                    resumes += 1;
                }
                _ => (),
            }
        }
        let [a, b] = sends[..] else {
            panic!("expected two writes")
        };
        let mut stdout = Vec::new();
        assert_eq!(script.run(&mut stdout, 64).unwrap(), ["()"]);
        let (lines, tail) = stdout.as_chunks::<2>();
        assert!(tail.is_empty());
        let log: Vec<u64> = lines
            .iter()
            .map(|s| {
                assert_eq!(s[1], b'\n');
                u64::from(s[0] - b'0')
            })
            .collect();
        writeln!(
            proof,
            "def out{i} : Key := ⟨{parent},{op}⟩
def action{i} : Trace 1 Unit :=
  .ask ⟨out{i},fun _ => {a}⟩ 7 fun _ => .ask ⟨out{i},fun _ => {b}⟩ 8 fun _ => .ret ()
def arm{i} (_ : Nat) := repeatK {resumes}
def row{i} : Row 1 := fun m => m.key = out{i} ∧ {escapes} = true
theorem fits{i} : (action{i}.handle (raw out{i}) (fun _ => true) Trace.ret arm{i}).Fits
    row{i} (fun _ => True) := by
  repeat' first | exact True.intro | rfl | apply And.intro | intro
theorem total{i} : ∃ log v, observe out{i}
    (action{i}.handle (raw out{i}) (fun _ => true) Trace.ret arm{i}) [] = .ret (log, v) ∧ True :=
  final_output out{i} _ fits{i} (fun _ h => h.1) []
theorem result{i} : listen out{i} (raw out{i}) (fun _ => true) Trace.ret arm{i}
    action{i} [] = .ret ({log:?}, ()) := by rw [dispatch]; rfl
#print axioms fits{i}
#print axioms total{i}
#print axioms result{i}"
        )
        .unwrap();
    }
    choice::check(prelude, proof);
    proof.push_str("end HostChecks\n");
}
