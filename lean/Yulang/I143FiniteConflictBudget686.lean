import Yulang.I143MixedCellShallow686

/-! Exact work-list size for the finite support oracle, before the
filters. The factored variant need not repeat equal operation keys. -/
namespace Yulang.I143.C686.FiniteConflictBudget
open Common (Occurrence)
open CommonSignedChoiceSolver (Problem)
open ConflictWitness (Edge Legal)
open FiniteConflictSolve (choices solve supported)
open FiniteConflictCheck (locations)
open ConflictFibres (fibre headFibre hasWitness hasWitness_exact)

theorem choices_count (L : List A) : (choices L).length = 2^L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [choices,List.length_append,List.length_map,List.length_cons,Nat.pow_succ,ih]
    omega

private theorem count_position (U : List Occurrence) (ids : List (Fin n)) :
    (ids.flatMap (fun i => U.map (fun p => (i,p)))).length = ids.length * U.length := by
  induction ids with
  | nil => simp
  | cons i ids ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.add_mul,ih,Nat.one_mul]
    omega

theorem count_locations (n : Nat) (U : List Occurrence) : (locations n U).length = n * U.length := by
  unfold locations
  rw [count_position,List.length_ofFn]

theorem exact_candidate_count (n : Nat) (U : List Occurrence) :
    (choices (locations n U)).length = 2^(n*U.length) := by rw [choices_count,count_locations]

theorem output_bound (p : Problem n) (edges : List (Edge n)) (U : List Occurrence) :
    (solve U p edges).length ≤ 2^(n*U.length) := by
  unfold solve
  rw [← exact_candidate_count n U]
  exact List.filter_sublist.length_le

def uniqueCheck (p : Problem n) (edges : List (Edge n)) (U : List Occurrence) : Bool :=
  let keys := (U.map Prod.fst).eraseDups
  (p.heads.all (fun s => keys.contains s.2.1)) &&
    (keys.all fun k => !(solve (fibre U k) (headFibre p k) edges).isEmpty)

theorem uniques_exact (p : Problem n) (edges : List (Edge n)) (U : List Occurrence) :
    uniqueCheck p edges U = true ↔ hasWitness p edges U = true := by
  unfold uniqueCheck hasWitness
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,List.mem_eraseDups]

theorem exists_match (p : Problem n) (edges : List (Edge n)) (U : List Occurrence) :
    uniqueCheck p edges U = true ↔ ∃ R, p.Models R ∧ Legal edges R ∧ supported U R :=
  (uniques_exact p edges U).trans (hasWitness_exact p edges U)

end Yulang.I143.C686.FiniteConflictBudget
