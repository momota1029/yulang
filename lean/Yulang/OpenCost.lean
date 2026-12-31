import Yulang.OpenStep

/-!
# Structural work and residual ports of open comparisons

The two child jobs share the structural budget left by the parent.
An exposed arrow also emits two row endpoints. A retained value head
can also supply a necessary bound in addition to the exact comparison. The bounds count ports independently of the size
of the terms referenced by these ports.
-/

namespace Yulang.OpenGraph

open Inference
variable {m : Nat}
local notation "T" => TyTerm (Fin m)

private theorem acc_length (pol : Bool) (t : T) (tail : List T) :
    (frontAcc pol t tail).length ≤ exposed pol t + tail.length := by
  induction t generalizing tail with
  | union x y l r | inter x y l r =>
    have := l (frontAcc pol y tail)
    have := r tail
    cases pol <;> simp [frontAcc, exposed] <;> omega
  | _ => cases pol <;> simp [frontAcc, exposed] <;> omega

theorem front_length_le (pol : Bool) (xs : List T) :
    (front pol xs).length ≤ visits pol xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.le_trans (acc_length pol x (front pol xs)) (Nat.add_le_add_left ih _)

private theorem heads_cost (a b : Shape m) :
    let s := heads ⟨a.unpack, b.unpack⟩ a b
    s.children + a.unpack.length + b.unpack.length ≤ weight a.unpack + weight b.unpack ∧
    s.ports ≤ 2 * (a.unpack.length + b.unpack.length) := by
  have ha := length_le_weight a.unpack
  have hb := length_le_weight b.unpack
  dsimp only
  rw [heads.eq_def]
  split
  · rw [pair_weight, pair_weight]
    simp only [Step.children, Step.ports, Job.size, Shape.unpack, List.length_map]
    omega
  · split
    · rw [tag_weight, tag_weight]
      simp only [Step.children, Step.ports, Job.size, Shape.unpack, List.length_map]
      omega
    · simp only [Step.children, Step.ports, Job.width]
      omega
  · rw [arrow_weight, arrow_weight]
    simp only [Step.children, Step.ports, Job.size, Rows.width, Shape.unpack, List.length_map]
    omega
  · simp only [Step.children, Step.ports, Job.width]
    omega

theorem step_cost (j : Job m) :
    j.visits + (step j).children ≤ j.size ∧ (step j).ports ≤ 2 * j.visits := by
  have l := visits_exact true j.left
  have r := visits_exact false j.right
  have ll := length_le_weight (front true j.left)
  have rr := length_le_weight (front false j.right)
  have xl := front_length_le true j.left
  have xr := front_length_le false j.right
  unfold step Job.size Job.visits
  dsimp only
  split
  · simp only [Step.children, Step.ports]
    omega
  · split
    · rename_i a b ha hb
      have cost := heads_cost a b
      rw [shape_exact ha, shape_exact hb] at cost
      omega
    · simp only [Step.children, Step.ports, Job.width]
      omega

private theorem progress (j : Job m) (h : step j ≠ .done) : (step j).children < j.size := by
  have pos : 0 < j.visits := by
    unfold step at h
    dsimp only at h
    split at h
    · exact False.elim (h rfl)
    · rename_i ne
      simp only [Bool.or_eq_true, List.isEmpty_iff, not_or] at ne
      exact Nat.add_pos_left (nonzero _ _ ne.1) _
  have := (step_cost j).1
  omega

theorem one_lt (j p : Job m) (h : step j = .one p) : p.size < j.size := by
  have lt := progress j (by rw [h]; intro e; cases e)
  rw [h] at lt
  exact lt

theorem two_lt (j p q : Job m) (h : step j = .two p q) : p.size + q.size < j.size := by
  have lt := progress j (by rw [h]; intro e; cases e)
  rw [h] at lt
  exact lt

theorem arrow_lt (j : Job m) (u v : Rows m) (p q : Job m) (h : step j = .arrow u v p q) :
    p.size + q.size < j.size := by
  have lt := progress j (by rw [h]; intro e; cases e)
  rw [h] at lt
  exact lt

end Yulang.OpenGraph
