import Yulang.DemandEliminate
import Yulang.FiniteWorklist

/-!
# From a finite graph of unconditional inequalities to bound checks

The directed edges are fixed across all branches. Search from each
slot once before checking the alternatives. Keep reachable targets
in indexed rows so pairwise tests do not repeat the worklist.
-/
namespace Yulang.Demand

open Inference (Comp)
open SignedStructural FiniteWorklist

attribute [local instance] FiniteWorklist.finMembership

variable {n : Nat}

namespace Flow

private def flags : List (Fin n) → Vector Bool n
  | [] => Vector.replicate _ false
  | i :: is => (flags is).set i true

private theorem flags_iff (xs : List (Fin n)) (j : Fin n) :
    (flags xs)[j.val] = true ↔ j ∈ xs := by
  induction xs with
  | nil => simp [flags]
  | cons i is ih =>
    by_cases eq : i = j
    · subst i; simp [flags]
    · have ne : i.val ≠ j.val := fun h => eq (Fin.ext h)
      simp [flags, ne, ih, Ne.symm eq]

private def table (next : Fin n → List (Fin n)) :=
  Vector.ofFn fun i : Fin n => flags (reachable next n i)

private theorem table_iff (next : Fin n → List (Fin n)) (i j : Fin n) :
    (table next)[i.val][j.val] = true ↔ Path next i j := by
  simp only [table, Vector.getElem_ofFn, Fin.eta, flags_iff]
  exact reachable_exact next n (List.finRange n) (fun _ => List.mem_finRange _) (by simp) i j

def graph (next : Fin n → List (Fin n)) : Flow (Fin n) :=
  let rows := table next
  { reach := fun i j => rows[i.val][j.val]
    refl := fun i => (table_iff next i i).mpr (.nil _)
    trans := fun h k => (table_iff next _ _).mpr
      (((table_iff next _ _).mp h).append ((table_iff next _ _).mp k)) }

theorem graph_iff (next : Fin n → List (Fin n)) (i j : Fin n) :
    (graph next).reach i j = true ↔ Path next i j := table_iff next i j

variable {d : Nat} {K : Type}
local notation "M" => model d K
local notation "C" => Comp M

theorem edges_iff (next : Fin n → List (Fin n)) (v : Fin n → C) :
    (graph next).Respects v ↔ ∀ i, ∀ j ∈ next i, Comp.le M (v i) (v j) := by
  constructor
  · exact fun h i j edge => h i j ((graph_iff ..).mpr (.cons edge (.nil _)))
  · intro edges i j h
    have path := (graph_iff ..).mp h
    clear h
    induction path with
    | nil => exact ⟨.refl _, row_refl _⟩
    | cons edge _ tail =>
      have first := edges _ _ edge
      exact ⟨.trans first.1 tail.1, fun o ho => tail.2 o (first.2 o ho)⟩

theorem solve_graph_iff [DecidableEq K] (next : Fin n → List (Fin n))
    (q : Circuit (Bound (Fin n) C)) :
    q.solve (graph next) = true ↔ ∃ v, (∀ i, ∀ j ∈ next i, Comp.le M (v i) (v j)) ∧
      q.Holds (Bound.Holds v) := by
  rw [Circuit.solve_iff]
  exact exists_congr fun v => and_congr_left fun _ => edges_iff next v

end Flow
end Yulang.Demand
