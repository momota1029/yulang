import Yulang.DemandSpine

/-!
# Decomposing uses of a curried function

A left atom constrains one input. A right atom asks the body for an
output. Both kinds can occur below either side of a disjunction. The
remaining arity decreases without traversing the inner circuit to
renumber its slots.
-/
namespace Yulang.Demand.Spine

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d n : Nat} {K Op : Type}
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M

abbrev Goal (n : Nat) (α : Type) := (Fin n × α) ⊕ α

def describe : (k : Nat) → k ≤ n → C → Circuit (Goal n C)
  | 0, _, c => .atom (.inr c)
  | k+1, h, c =>
    (arrowCircuit c.1).subst fun p =>
      .both (.atom (.inl (⟨k, h⟩, p.1))) (describe k (Nat.le_of_succ_le h) p.2)

def Fits (v : Fin n → C) (b : C) : Goal n C → Prop
  | .inl (i, a) => Comp.le M a (v i)
  | .inr c => Comp.le M b c

theorem describe_iff (v : Fin n → C) (b : C) (k : Nat) (h : k ≤ n) (c : C) :
    (describe k h c).Holds (Fits v b) ↔
      Comp.le M (arrow (fun i => v (Fin.castLE h i)) b) c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    let u := fun i : Fin k => v (Fin.castLE (Nat.le_of_succ_le h) i)
    rw [describe]
    refine (Circuit.subst_iff _ _ _ (Symbolic.Fits (v ⟨k, h⟩) (arrow u b)) ?_).trans ?_
    · intro p
      exact and_congr Iff.rfl (ih _ p.2)
    · exact (arrowCircuit_iff (v ⟨k,h⟩) (arrow u b) c.1).trans (and_iff_left (row_bottom c.2)).symm

variable [DecidableEq K]
variable {s : Op → Signature (model d K) K} {Γ : List (Binding (model d K) Op K (Fin d))}
  {ctx : Locals (Comp (model d K))} {body : Expr Op K (Fin d)}
  {uses : Plan (Comp (model d K))} {budget rest : Nat}

theorem goals_iff (h : Matches ctx Γ) {p : Circuit C}
    (r : Plan.reify ctx uses budget = some (p, rest)) (v : Fin n → C) (b : C) :
    (p.subst (describe n (Nat.le_refl n))).Holds (Fits v b) ↔
      Plan.Holds (BindingLookup M V s (.mono (arrow v b) :: Γ)) uses := by
  rw [← Plan.reify_iff h r]
  exact Circuit.subst_iff _ _ _ _ fun c => describe_iff v b _ _ c

def Tests (v : Fin n → C) (R : C → Prop) : Goal n C → Prop
  | .inl (i, a) => Comp.le M a (v i)
  | .inr c => R c

/-- Fix all inputs first. Every satisfying path must use a result.
Then any feasible path certifies existence of a least body result,
which can witness all its output tests simultaneously. -/
theorem tests_iff (h : Matches ctx Γ) (ok : directedMany n ctx body = true)
    (v : Fin n → C) (p : Circuit (Goal n C)) (strict : p.eval Sum.isLeft = false) :
    p.Holds (Tests v (Typing M V s (((List.ofFn v).map Binding.mono) ++ Γ) body)) ↔
      ∃ b, Typing M V s (((List.ofFn v).map Binding.mono) ++ Γ) body b ∧ p.Holds (Fits v b) := by
  constructor
  · intro sat
    have existsBody : ∃ b, Typing M V s (((List.ofFn v).map Binding.mono) ++ Γ) body b := by
      apply Classical.byContradiction
      intro missing
      have hit : p.eval Sum.isLeft = true := by
        rw [Circuit.eval_iff]
        refine p.Holds_mono ?_ sat
        rintro (⟨i,a⟩ | c) t
        · rfl
        · exact (missing ⟨_, t⟩).elim
      simp [strict] at hit
    obtain ⟨_, someTy⟩ := existsBody
    obtain ⟨b, typed, least⟩ := directedMany_least v h ok someTy
    refine ⟨b, typed, p.Holds_mono ?_ sat⟩
    rintro (⟨i,a⟩ | c) t
    · exact t
    · exact least t
  · rintro ⟨b, typed, sat⟩
    refine p.Holds_mono ?_ sat
    rintro (⟨i,a⟩ | c) t
    · exact t
    · exact widen typed t

end Yulang.Demand.Spine
