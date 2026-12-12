import Fresh.EffectFromOnce

/-! The closed first-order source fragment has no abstract receiver
    or external environment to refine. An over-application which the
    open solver suspends cannot acquire a typing in this fragment. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source
open Yulang

namespace Program
variable (p : Program) {S : Type}

def solve : Option (Answer 0 p.size) :=
  if p.args.arity ≤ p.positional.length then
    match p.infer with
    | .ready a => some a
    | _ => none
  else none

theorem wait_impossible (h : p.infer = .wait) : p.positional.length < p.args.arity := by
  apply Nat.lt_of_not_ge
  intro fits
  obtain ⟨site,g,wait⟩ := p.deferred.mp h
  exact p.settled fits site g wait

theorem solved (a) : p.solve = some a ↔ p.infer = .ready a := by
  rw [solve]
  split
  · cases p.infer <;> simp
  next no =>
    constructor
    · intro bad; contradiction
    · intro ok
      exact False.elim (no (p.limit (p.sound ok (fun _ : Unit => .bottom) (fun _ => .bottom))))

theorem failed : p.solve = none ↔ ¬ p.HasSolution := by
  rw [← p.feasible]
  simp only [← p.solved]
  cases p.solve <;> simp

theorem total (tg : Graph 0 S) (target : Layer 0 S) :
    (∃ a, p.solve = some a ∧ a.types.Instance Structural.rowLe tg target) ↔
      p.Instance tg target := by
  simp only [p.solved,p.principal]

end Program

namespace LetCall
variable (e : LetCall) {S : Type}

def solve : Option (Answer 0 e.size × Nat) :=
  if e.initial.args.arity ≤ e.initial.positional.length then
    match e.infer with
    | .ready res => some res
    | _ => none
  else none

theorem limit {z n} {m : Graph 0 S} {v} (h : e.Typing z n m v) :
    e.initial.args.arity ≤ e.initial.positional.length := by
  obtain ⟨_,_,initial,_⟩ := h
  exact e.initial.limit initial

theorem wait_impossible (h : e.infer = .wait) :
    e.initial.positional.length < e.initial.args.arity :=
  Nat.lt_of_not_ge fun fits => e.settled fits h

theorem solved (a n) : e.solve = some (a,n) ↔ e.infer = .ready (a,n) := by
  rw [solve]
  split
  · cases e.infer <;> simp
  next no =>
    constructor
    · intro bad; contradiction
    · intro ok
      exact False.elim (no (e.limit (e.sound ok (fun _ : Unit => .bottom) (fun _ => .bottom))))

theorem failed : e.solve = none ↔ ¬ e.HasSolution := by
  rw [← e.feasible]
  simp only [← e.solved]
  cases e.solve with
  | none => simp
  | some pair => obtain ⟨_,_⟩ := pair; simp

theorem total (n) (tg : Graph 0 S) (target : Layer 0 S) :
    (∃ a, e.solve = some (a,n) ∧ a.types.Instance Structural.rowLe tg target) ↔
      e.Instance n tg target := by
  simp only [e.solved,e.principal]

theorem run_safe {a n} (h : e.solve = some (a,n)) :
    ∃ r, e.run = some r ∧ r.arity = n ∧ e.initial.Supports a n r :=
  e.safe ((e.solved ..).mp h)

end LetCall
end Fresh.Effect.Branch.Regular.Nested.Args.Source
