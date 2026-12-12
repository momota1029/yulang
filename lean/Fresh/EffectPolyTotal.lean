import Fresh.EffectPolyInfer

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly
open Yulang
variable {k : Nat} {S : Type} {le : Order k}


theorem Uses.limit {f : Lambda} {Γ tag} {m : Graph 0 S} {v : Ref k → S}
    {s b a z} (h : Uses.Types f Γ tag m v s b a z) (u : Unique a)
    (base : ∀ ns, BaseScope ns Γ) : b.Fits f := by
  induction b generalizing s with
  | result => exact trivial
  | letVal _ _ _ ih =>
    obtain ⟨_,_,rest⟩ := h
    exact ih rest u
  | apply _ _ _ _ ih =>
    obtain ⟨_,_,_,_,_,_,rest⟩ := h
    exact ih rest u
  | call _ _ _ ih =>
    obtain ⟨_,⟨_,_,_,_,df,actual,sup,_,_,app,_⟩,rest⟩ := h
    refine ⟨?_,ih rest u.split.2⟩
    rw [← Arguments.used_length actual sup]
    exact df.limit u.split.1 (base _) app

namespace Block
variable (e : Block)

theorem limit {z n} {m : Graph 0 S} {v} (h : e.Typing z n m v) :
    e.body.Fits e.fn := by
  have u : Unique (last (m := e.fn.count) (l := e.body.count e.fn) (fresh e.count)) :=
    (unique _).split.2
  exact Uses.limit h.2 u (fun _ => frozen_base _)

/-- Delayed applications beyond the curried suffix cannot type-check
    in this closed fragment. This projection is specific to Block. -/
def solve : Option (Answer 0 e.size × Nat) :=
  match e.infer with
  | .ready pair => some pair
  | .fail | .wait => none

theorem solved (a n) : e.solve = some (a,n) ↔ e.infer = .ready (a,n) := by
  cases h : e.infer <;> simp [solve,h]

theorem failed : e.solve = none ↔ ¬ e.HasSolution := by
  rw [← e.feasible]
  cases h : e.infer with
  | wait | fail => simp [solve,h]
  | ready pair => obtain ⟨a,n⟩ := pair; simp [solve,h]

end Block
end Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly
