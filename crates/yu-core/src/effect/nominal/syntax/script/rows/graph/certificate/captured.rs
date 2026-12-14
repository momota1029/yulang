//! Extract the recursive call operands and return slots from the image.
//! The body below models the scalar part of this one source program.
use super::*;
use crate::effect::nominal::syntax::script::{Event, Flow};
use crate::recursive::branch::{
    Step,
    handlers::{Kind, Op},
};
use std::fmt::Write;

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    let src = r#"act ask:
    our get: () -> int
my h (a:[ask] _) = catch a:
    ask::get(), k -> {my f=h(k 4); \x -> f (x+2) + 1}
our run ()=h(({my n=ask::get()+ask::get()+ask::get()+ask::get(); \x -> n+x}),3)
run()"#;
    let script = prelude.compile_script(src.into()).unwrap();
    let roots = script.run(&mut Vec::new(), 64).unwrap();
    let answer = roots[0].parse::<u64>().unwrap();
    assert_eq!(answer, 31);
    let Flow::Control { steps, publish } = &script.flow else {
        panic!("missing control flow")
    };
    let mut calls = steps.iter().filter_map(|step| match step {
        Step::Handler(op) => match op.as_ref() {
            Op::Invoke(c) => Some(c),
            _ => None,
        },
        _ => None,
    });
    let call = calls.next().unwrap();
    assert!(calls.next().is_none());
    let Step::Handler(owner) = &steps[call.owner] else {
        unreachable!()
    };
    let Op::Enter(code) = owner.as_ref() else {
        unreachable!()
    };
    let first = code.first;
    let limit = code.body_end;
    let [(to_f, from_f), (to_x, from_x)] = call.args[..] else {
        panic!("expected two arguments")
    };
    let dst = call.dest;
    let src = code.value.unwrap();
    assert!(code.clauses.is_empty() && code.snapshot);
    assert_eq!([to_f, to_x], [first, first + 1]);
    assert!(Event::kind(publish, from_f) == Kind::Closure);
    assert!(Event::kind(publish, from_x) == Kind::Scalar);
    writeln!(
        proof,
        "namespace CapturedChecks
open Fresh Fresh.ScriptHandler Fresh.ScriptEscape.CapturedCall Fresh.Effect
def window (blank : V) : Window V where
  first := {first}
  owns i := decide ({first} ≤ i ∧ i < {limit})
  blank := blank
  target := by decide
  argument := by decide
theorem inputs (blank : V) (caller : Cells V) :
    ScriptCall.invoke (window blank).owns blank caller [({to_f},{from_f}),({to_x},{from_x})] =
      localCells (window blank) caller {from_f} {from_x} := by
  exact congrFun (congrFun (congrFun (ScriptEscape.CapturedCall.inputs (window blank))
    caller) {from_f}) {from_x}
theorem returned (blank : V) (caller final : Cells V) :
    let r := ScriptCall.deliver (window blank).owns caller final {src} {dst}
    r {dst} = final {src} ∧ r {to_f} = caller {to_f} ∧ r {to_x} = caller {to_x} := by
  exact ⟨rfl,rfl,rfl⟩

def body : Nat → Body 0 Nat
  | 0 => .write {src} (fun c => 16 + c {to_x}) .done
  | n+1 =>
    .write {from_f} (fun c => c {to_f} - 1) <|
    .write {from_x} (fun c => c {to_x} + 2) <|
    .call {from_f} {from_x} {src} {dst} (body n)
      (.write {src} (fun c => c {dst} + 1) .done)
def initial (i : Nat) := if i = {to_f} then 4 else if i = {to_x} then 3 else 0
theorem observed : (run (window 0) (staged (window 0)) (body 4) initial).bind
    (fun r => .ret (r {src})) = .ret {answer} := by
  rw [ScriptEscape.CapturedCall.inputs]
  rfl
#print axioms inputs
#print axioms returned
#print axioms observed
end CapturedChecks"
    )
    .unwrap();
}
