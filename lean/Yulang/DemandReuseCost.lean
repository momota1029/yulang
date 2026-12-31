import Yulang.DemandBuildForm
import Yulang.DemandInstantiate
import Yulang.DemandRepeated

/-! # One open body across arbitrary instantiations

The old cost counts the result-directed circuits constructed for each
goal. The new one counts the syntax to summarize once, and then the
actual circuit nodes or the number of tests run per instance. Types,
rows, and the cost inside a comparison are not unit-time claims.
-/
namespace Yulang.Demand.Interface.Scale

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d k i : Nat} {K Op : Type}
local notation "M" => model d K
local notation "C" => Comp M
local notation "E" => Expr Op K (Fin d)
local notation "F" => Form (Fin k) d K

def identity (j : Fin k) : F := ⟨⟨.slot j, .slot j⟩, .yes⟩

variable [DecidableEq K]

private theorem idempotent (j : Fin k) :
    (Form.pure (.base .bool)).branch (identity j : F) (identity j) = identity j := by
  have ok : (Output.known (.base .bool) : Output (Fin k) d K).test (.base .bool) = .yes := by
    change (if StructuralDecisions.checkSigned (.base .bool : Ty d K) (.base .bool)
      then Circuit.yes else .no) = _
    rw [ite_eq_left ((StructuralDecisions.checkSigned_exact ..).mpr (.refl _))]
  simp only [Form.branch, Form.pure, identity, Output.merge, Footprint.combine, ok, ite_true]
  rfl

theorem build_tower (s : Op → Signature M K) (ctx : Locals C) (n : Nat) (hi : i < k) :
    build s (Table.start k ctx) (tower i n) = some (identity ⟨i, hi⟩) := by
  have slot : build s (Table.start k ctx) (.var i) = some (identity ⟨i, hi⟩) := by
    simp only [build, Table.load, Table.get, Table.start, Nat.not_lt_zero, ite_false,
      Nat.sub_zero, dite_eq_left hi]
    rfl
  induction n with
  | zero => exact slot
  | succ n ih =>
    rw [tower, build, slot, ih, build]
    exact congrArg some (idempotent _)

theorem port_cost (j : Fin k) (c : C) :
    ((identity j).port.test c).nodeCount ≤ 3 ∧ ((identity j).port.test c).atomCount ≤ 2 := by
  obtain ⟨t, r⟩ := c
  cases t <;> first
    | exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | exact ⟨Nat.le_add_right 1 2, Nat.le_add_right 1 1⟩

def charge (p : F) (xs : List ((Fin k → C) × C)) : Nat × Nat :=
  ((xs.map fun x => (p.port.test x.2).nodeCount).sum,
    (xs.map fun x => (p.measure x.1 x.2).2).sum)

private theorem charge_le (j : Fin k) (xs : List ((Fin k → C) × C)) :
    (charge (identity j) xs).1 ≤ 3 * xs.length ∧
    (charge (identity j) xs).2 ≤ 2 * xs.length := by
  unfold charge
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ⟨bound, atoms⟩ := port_cost j x.2
    have visits := ((identity j : F).measure_exact x.1 x.2).2
    have zero : (identity j : F).guard.atomCount = 0 := rfl
    simp only [List.map_cons, List.sum_cons, List.length_cons] at *
    omega

/-- No uniformity condition on the instantiations or their targets.
The same summary handles different assignments, including failures. -/
theorem reuse_tower (s : Op → Signature M K) (ctx : Locals C) (n : Nat) (hi : i < k)
    (xs : List ((Fin k → C) × C)) :
    ∃ p, build s (Table.start k ctx) (tower i n) = some p ∧
      visits (tower i n : E) + (charge p xs).1 ≤ 3*n + 1 + 3*xs.length ∧
      (charge p xs).2 ≤ 2*xs.length := by
  have h := charge_le ⟨i, hi⟩ xs
  exact ⟨_, build_tower s ctx n hi, by rw [visits_tower]; exact Nat.add_le_add_left h.1 _, h.2⟩

end Yulang.Demand.Interface.Scale
