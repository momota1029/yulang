import Yulang.OpenPlan
import Yulang.OpenBounds

/-!
# Residual obligations at a lower approximation

A passive failure persists at every larger assignment. Other failures
leave the problem open. Keep looking for a decisive failure even after
seeing an inconclusive one.
-/

namespace Yulang.OpenGraph

open SignedStructural
variable {m d : Nat} {K : Type}
local notation "R" => Fin m → Directed.Row d K
local notation "V" => Fin m → Ty d K
local notation "B" => List (Job m)

theorem projection_exact (r : R) (v : V) (p : TypeConstraintGraph.Problem m) :
    let s := pack p
    TypeConstraintGraph.Holds (model d K) r v p ↔
      (∀ q ∈ s.rows, q.holds (assign r v)) ∧
      (∃ z, ValueBounds.Models RowLe (edges r s.bounds) z ∧ restrict z = v) ∧
      ∀ j ∈ s.guards, j.holds (assign r v) := by
  dsimp only
  rw [pack_eq]
  rw [edges_exact r _ (compile p).plan_flat, ← compile_exact r v, ← Tree.plan_exact]
  rfl

theorem projection_size (r : R) (p : TypeConstraintGraph.Problem m) :
    let s := pack p
    (edges r s.bounds).length + (s.guards.map Job.width).sum +
      (s.rows.map Rows.width).sum ≤ 2 * inputSize p := by
  dsimp only
  rw [pack_eq]
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add (edges_length r _) (Nat.le_refl _))
    (Nat.le_refl _))
  have h := compile_cost p
  change (compile p).plan.width ≤ _
  rw [Tree.plan_width]
  exact Nat.le_trans h.2 (Nat.mul_le_mul_left _ h.1)

inductive Review where
  | accept
  | refute
  | pending

def Review.Valid (r : R) (v : V) (js : B) : Review → Prop
  | .accept => ∀ j ∈ js, j.holds (assign r v)
  | .refute => ∀ w : V, (∀ i, Subtype (v i) (w i)) → ¬ ∀ j ∈ js, j.holds (assign r w)
  | .pending => (¬ ∀ j ∈ js, j.holds (assign r v)) ∧ js.all Job.passive ≠ true

variable [DecidableEq K]

def review (r : R) (v : V) : B → Review
  | [] => .accept
  | j :: js =>
    if j.check r v then review r v js
    else if j.passive then .refute
    else match review r v js with
      | .refute => .refute
      | _ => .pending

theorem review_valid (r : R) (v : V) (js : B) : (review r v js).Valid r v js := by
  induction js with
  | nil => simp [review, Review.Valid]
  | cons j js ih =>
    rw [review]
    have lift (no : Review.Valid r v js .refute) : Review.Valid r v (j :: js) .refute :=
      fun w le sat => no w le (List.forall_mem_cons.mp sat).2
    split
    · rename_i ok
      have yes := (Job.check_exact _ _ _).mp ok
      cases h : review r v js <;> rw [h] at ih
      · exact List.forall_mem_cons.mpr ⟨yes, ih⟩
      · exact lift ih
      · exact ⟨fun sat => ih.1 (List.forall_mem_cons.mp sat).2,
          fun all => ih.2 (Bool.and_eq_true_iff.mp (by simpa only [List.all_cons] using all)).2⟩
    · rename_i bad
      have no := mt (Job.check_exact _ _ _).mpr bad
      split
      · rename_i ok
        exact fun w le sat => no (Job.narrow r le ok (List.forall_mem_cons.mp sat).1)
      · rename_i non
        have openJob : Review.Valid r v (j :: js) .pending :=
          ⟨fun sat => no (List.forall_mem_cons.mp sat).1, by simp [non]⟩
        cases h : review r v js <;> rw [h] at ih
        · exact openJob
        · exact lift ih
        · exact openJob

end Yulang.OpenGraph
