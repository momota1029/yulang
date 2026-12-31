import Yulang.OpenCompile
import Yulang.OpenSeal

/-!
# Separating open comparisons by their role

Send flat jobs to the value bounds solver. From any other job,
extract a necessary bound and retain the exact comparison as a guard.
Keep all the row obligations. A single accumulator traversal
preserves the original order within each list.
-/

namespace Yulang.OpenGraph

open Inference SignedStructural

variable {m d : Nat} {K : Type}
local notation "V" => Fin m → Comp (model d K)

structure Plan (m : Nat) where
  bounds : List (Job m)
  guards : List (Job m)
  rows : List (Rows m)

def Plan.holds (ρ : V) (s : Plan m) : Prop :=
  (∀ q ∈ s.rows, q.holds ρ) ∧
  (∀ j ∈ s.bounds, j.holds ρ) ∧
  ∀ j ∈ s.guards, j.holds ρ

def Plan.width (s : Plan m) : Nat :=
  (s.bounds.map Job.width).sum + (s.guards.map Job.width).sum + (s.rows.map Rows.width).sum

def Tree.planAcc : Tree m → Plan m → Plan m
  | .done, s => s
  | .block j, s =>
    if j.flat then {s with bounds := j :: s.bounds}
    else {s with bounds := j.seal :: s.bounds, guards := j :: s.guards}
  | .rows q, s => {s with rows := q :: s.rows}
  | .both l r, s => l.planAcc (r.planAcc s)

def Tree.plan (t : Tree m) : Plan m := t.planAcc ⟨[], [], []⟩

private def Plan.sorted (s : Plan m) : Prop :=
  (∀ j ∈ s.bounds, j.flat = true) ∧ ∀ j ∈ s.guards, j.flat = false

private theorem Tree.planAcc_sorted (t : Tree m) (s : Plan m) (h : s.sorted) :
    (t.planAcc s).sorted := by
  induction t generalizing s with
  | done | rows => exact h
  | block j =>
    cases eq : j.flat <;> simpa [planAcc, eq, Plan.sorted, Job.seal_flat] using h
  | both l r first second => exact first _ (second s h)

theorem Tree.plan_flat (t : Tree m) : ∀ j ∈ t.plan.bounds, j.flat = true :=
  (t.planAcc_sorted ⟨[], [], []⟩ (by simp [Plan.sorted])).1

theorem Tree.plan_guards (t : Tree m) : ∀ j ∈ t.plan.guards, j.flat = false :=
  (t.planAcc_sorted ⟨[], [], []⟩ (by simp [Plan.sorted])).2

theorem Tree.planAcc_exact (ρ : V) (t : Tree m) (s : Plan m) :
    (t.planAcc s).holds ρ ↔ t.holds ρ ∧ s.holds ρ := by
  induction t generalizing s with
  | done => simp [planAcc, holds]
  | rows q => simp [planAcc, holds, Plan.holds, and_assoc]
  | block j =>
    cases eq : j.flat <;>
      simp only [planAcc, eq, holds, Plan.holds, List.forall_mem_cons, Bool.false_eq_true,
        ↓reduceIte] <;> grind only [Job.seal_sound]
  | both l r first second => rw [planAcc, first, second, holds, and_assoc]

theorem Tree.plan_exact (ρ : V) (t : Tree m) : t.plan.holds ρ ↔ t.holds ρ := by
  rw [plan, planAcc_exact]
  simp [Plan.holds]

theorem Tree.planAcc_width (t : Tree m) (s : Plan m) :
    (t.planAcc s).width = t.width + s.width := by
  induction t generalizing s with
  | done => simp [planAcc, width]
  | rows q => simp only [planAcc, Plan.width, width, List.map_cons, List.sum_cons]; omega
  | block j =>
    cases eq : j.flat <;> simp [planAcc, eq, Plan.width, width, Job.seal_width] <;> omega
  | both l r first second => rw [planAcc, first, second, width, Nat.add_assoc]

theorem Tree.plan_width (t : Tree m) : t.plan.width = t.width := by
  rw [plan, planAcc_width]
  rfl

/-- Fold the source list directly. Only the factorization of the current
inequality needs a tree, regardless of the number of inequalities. -/
def pack (p : TypeConstraintGraph.Problem m) : Plan m :=
  p.foldr (fun c s => (factor (single c)).planAcc s) ⟨[], [], []⟩

theorem pack_eq (p : TypeConstraintGraph.Problem m) : pack p = (compile p).plan := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    change (factor (single c)).planAcc (pack p) = (factor (single c)).planAcc (compile p).plan
    rw [ih]

theorem pack_flat (p : TypeConstraintGraph.Problem m) : ∀ j ∈ (pack p).bounds, j.flat = true := by
  rw [pack_eq]
  exact Tree.plan_flat _

end Yulang.OpenGraph
