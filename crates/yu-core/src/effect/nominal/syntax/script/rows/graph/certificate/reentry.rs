//! Use the actual pack, route and open sites of a nested reinstallation.
//! The arithmetic and the arm syntax below model this fixture only.
use super::*;
use crate::effect::{
    infer::Row,
    nominal::syntax::script::{Event, Flow},
};
use crate::recursive::branch::{
    Step,
    handlers::{Closing, Op, Source},
};
use std::fmt::Write;

fn control(step: &Step) -> Option<&Op> {
    match step {
        Step::Handler(op) => Some(op),
        _ => None,
    }
}

fn opened(steps: &[Step], slot: usize) -> Vec<usize> {
    steps
        .iter()
        .filter_map(control)
        .filter_map(|op| match op {
            Op::Closing(Closing::Open {
                from, tag, other, ..
            }) if *from == slot => {
                assert!(other.is_empty());
                Some(*tag)
            }
            _ => None,
        })
        .collect()
}

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    let src = r#"act ask:
    our get: () -> int
my h (a:[ask] _) = catch a:
    ask::get(), k -> {my f=h(k 4); my n=f 7; \x -> n+x}
our run ()=h(({my n=ask::get()+ask::get(); \x -> n+x}),3)
run()"#;
    let script = prelude.compile_script(src.into()).unwrap();
    let active = script.schemes()[0].1.activate(&[], &[Row::new()]).unwrap();
    assert_eq!(active.steps, [Row::new()]);
    let roots = script.run(&mut Vec::new(), 64).unwrap();
    let value = roots[0].parse::<u64>().unwrap();
    assert_eq!(value, 25);
    let Flow::Control { steps, publish } = &script.flow else {
        panic!("no handler")
    };
    let (gate, from, tags, target) = steps
        .iter()
        .enumerate()
        .find_map(|(pc, step)| match control(step)? {
            Op::Closing(Closing::Route { from, tags, target }) => Some((pc, *from, tags, *target)),
            _ => None,
        })
        .unwrap();
    let Step::Set { to, from: original } = steps[target] else {
        panic!("no transfer")
    };
    assert_eq!(original, from);
    let code = steps
        .iter()
        .filter_map(control)
        .find_map(|op| match op {
            Op::Enter(code) => Some(code),
            _ => None,
        })
        .unwrap();
    assert!(code.snapshot && gate < target && target < code.after);
    let [.., Step::Set { to: late, .. }, Step::Jump(back)] = &steps[target..code.after] else {
        panic!("missing return from late dispatch")
    };
    assert!(gate < *back && *back < target);
    assert!(matches!(steps[back-1], Step::Set {to, ..} if to == *late));
    let known = opened(&steps[gate + 1..target], from);
    let extra = opened(&steps[target + 1..code.after], to);
    let complete = opened(&steps[code.after..], code.out.unwrap());
    let mut packs = Vec::new();
    let mut payloads = Vec::new();
    let mut requests = Vec::new();
    for (pc, step) in steps.iter().enumerate() {
        match control(step) {
            Some(Op::Closing(Closing::Pack { layout, .. })) => {
                // Project the single scalar capture. The other slots
                // can retain an answer or a function from the arm.
                let fields: Vec<_> = layout
                    .iter()
                    .enumerate()
                    .filter_map(|(i, src)| match src {
                        Source::Cell(reg)
                            if Event::kind(publish, *reg)
                                == crate::recursive::branch::handlers::Kind::Scalar =>
                        {
                            Some(i)
                        }
                        _ => None,
                    })
                    .collect();
                let [n] = fields[..] else {
                    panic!("expected a single scalar")
                };
                payloads.push((n, layout.len()));
                packs.push(pc);
            }
            Some(Op::Perform(q)) => {
                assert!(q.hidden.is_empty());
                requests.push(q.operation);
            }
            _ => (),
        }
    }
    assert_eq!(complete, packs);
    let [normal, arm] = packs[..] else {
        panic!("expected two closure sites")
    };
    let op = code.clauses[0].operation;
    let [(a, aw), (b, bw)] = payloads[..] else {
        unreachable!()
    };
    assert_eq!(requests, [op, op]);
    writeln!(
        proof,
        "namespace ReentryChecks
open Fresh Fresh.Effect Fresh.ScriptEscape Fresh.ScriptEscape.Reentry Fresh.ScriptHandlerState
def sites : Table := ⟨{known:?}, {complete:?}⟩
def routeTags : List Nat := {tags:?}
def lateTags : List Nat := {extra:?}
theorem route : routeTags = sites.extra ∧ lateTags = sites.extra := by decide +kernel
def get : Mark 0 := ⟨⟨0, {op}⟩, fun i => nomatch i⟩
def contract : Contract 0 := ⟨sites, (· = get), fun _ => False, fun _ => False⟩
def offset (tag : Nat) := if tag = {normal} then {a} else {b}
def capture (tag width n : Nat) : Closure Nat :=
  ⟨tag,(List.replicate width (.inl 0)).set (offset tag) (.inl n)⟩
def code : Code 0 Nat Nat Nat := fun tag fields x =>
  match fields[offset tag]? with
  | some (.inl n) => .ret (n+x)
  | _ => .ret 0
def prog : Program 0 0 Nat Nat Nat Nat Nat where
  accepts o _ _ := decide (o.key = get.key)
  value n _ := .ret (capture {normal} {aw} n)
  arm _ _ s := .again 4 s fun f => .call f 7 fun n => .finish (capture {arm} {bw} n)
def miss : Inv 0 Nat Nat Nat := fun _ _ => .ret 0
def generated (c : Closure Nat) : Nat → Trace 0 Nat :=
  let ts := if c.tag ∈ routeTags then lateTags else sites.known
  (Dispatch.select ts id (fun i => some (code i)) c).getD (miss c)
theorem dispatch : generated = linked sites code miss := by
  funext c
  unfold generated
  rw [route.1, route.2]
  rfl
def image := prog.lower generated
theorem faithful (t : Trace 0 Nat) (h : t.Fits contract.input (fun _ => True)) :
    contract.result (run (prog.lower (direct code)) t (load 0 fun _ => 0))
      (execute image 0 t fun _ => 0) := by
  rw [image, dispatch]
  apply execution contract prog code miss _ _ _ _ 0 _ t h
  · intro c _ x
    simp only [direct,code]
    split <;> trivial
  · intro x s
    change {normal} ∈ sites.complete
    decide
  · intro o v s _ _ c hc
    refine ⟨hc,fun _ => id,fun y => ?_⟩
    change {arm} ∈ sites.complete
    decide
  · intro o v s he no
    change o = get at he
    exact (no (by subst o; rfl)).elim
def action : Trace 0 Nat := .ask get 0 fun x => .ask get 0 fun y => .ret (x+y)
theorem observed : (execute image 0 action fun _ => 0).bind
    (fun c => generated c 3) = .ret {value} := by
  rw [← (faithful action ⟨rfl,fun _ => ⟨rfl,fun _ => trivial⟩⟩).1]
  rfl
#print axioms route
#print axioms faithful
#print axioms observed
end ReentryChecks"
    )
    .unwrap();
}
