import Yulang.SccLocal

/-! A size bound for the local certificate checker. Count adjacency
entries with multiplicity, including loops. The two flood budgets are
the exact fuel expressions used by SccProjection.search. Counts are
of graph items, not machine instructions or hash collision costs. -/
namespace Yulang.UnifiedInference.SccProjection.Local

open Components (Edge edges scatter transpose)

/-- Total size of the adjacency lists. -/
def arcCount (g : Graph) : Nat := (g.toList.map List.length).sum

theorem edge_count (g : Graph) : (edges g).length = arcCount g := by
  rw [edges, List.length_flatMap, arcCount]
  apply congrArg List.sum
  refine List.ext_getElem (by simp) ?_
  intro i h _
  have hi : i < g.size := by simpa using h
  simp [next, hi]

private theorem modify_le (rows : List (List Nat)) (i j : Nat) :
    ((rows.modify i (j :: ·)).map List.length).sum ≤ (rows.map List.length).sum + 1 := by
  induction rows generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero =>
      change (((j :: x) :: xs).map List.length).sum ≤ _
      simp
      omega
    | succ i =>
      change ((x :: xs.modify i (j :: ·)).map List.length).sum ≤ _
      simp only [List.map_cons, List.sum_cons]
      have := ih i
      omega

private theorem scatter_aux (es : List Edge) (g : Graph) :
    arcCount (es.foldl (fun a e => a.modify e.1 (e.2 :: ·)) g) ≤ arcCount g + es.length := by
  induction es generalizing g with
  | nil => simp
  | cons e es ih =>
    have step : arcCount (g.modify e.1 (e.2 :: ·)) ≤ arcCount g + 1 := by
      rw [arcCount, Array.toList_modify]
      exact modify_le _ _ _
    rw [List.foldl_cons, List.length_cons]
    exact Nat.le_trans (ih _) (by omega)

theorem scatter_le (n : Nat) (es : List Edge) : arcCount (scatter n es) ≤ es.length := by
  have zero : arcCount (Array.replicate n []) = 0 := by simp [arcCount, List.sum_replicate_nat]
  apply Nat.le_trans (scatter_aux es (Array.replicate n []))
  simp [zero]

theorem transpose_le (g : Graph) : arcCount (transpose g) ≤ arcCount g := by
  apply Nat.le_trans (scatter_le _ _)
  simp [edge_count]

theorem interior_le (t : Trace) : arcCount (interior t) ≤ arcCount t.before := by
  apply Nat.le_trans (scatter_le _ _)
  apply Nat.le_trans (List.length_filter_le _ _)
  simp [edge_count]

private theorem fold_count (rows : List (List Nat)) (initial : Nat) :
    rows.foldl (fun n xs => n + xs.length) initial = initial + (rows.map List.length).sum := by
  induction rows generalizing initial with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

def fuel (g : Graph) : Nat := g.foldl (fun n xs => n + xs.length) 1

theorem flood_fuel (g : Graph) (ss : List Nat) :
    fuel (g.push ss) = 1 + (arcCount g + ss.length) := by
  rw [fuel, ← Array.foldl_toList, fold_count, Array.toList_push]
  simp [arcCount]

def searchBudget (t : Trace) : Nat :=
  fuel ((interior t).push (fixed t)) + fuel ((transpose (interior t)).push (fixed t))

/-- This bound does not grow with the number of seed queries. -/
theorem search_bound (t : Trace) :
    searchBudget t ≤ 2 * (1 + t.before.size + arcCount t.before) := by
  have starts : (fixed t).length ≤ t.before.size :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
  rw [searchBudget, flood_fuel, flood_fuel]
  have := transpose_le (interior t)
  have := interior_le t
  omega

/-- Upper envelope for graph items checked. Count one per shape or
local predicate invocation, per hash key or graph edge submitted to an
index, and per unit of traversal fuel. Take the full length of every
batch even when a failing predicate would terminate the scan early.
Additional linear list construction and memory layout are not priced. -/
def volume (t : Trace) : Nat :=
  if t.after.size = t.before.size ∧ t.roots.size = t.before.size then
    let before := edges t.before
    let after := edges t.after
    let bounds := 2 + t.roots.size + t.seeds.length + t.before.size +
      arcCount t.before + t.after.size + arcCount t.after
    let checks := (List.range t.before.size).length + t.seeds.length + before.length + after.length
    let keys := (t.seeds.map t.root).length + after.length +
      (witnesses t (outward t) before).length
    let links := (before.filter fun e => t.root e.1 == t.root e.2).length +
      ((edges (interior t)).map Prod.swap).length
    bounds + checks + keys + links + searchBudget t
  else 2

/-- Linear in the wire data, independently of the number of components,
their diameter, and the number of source-to-seed paths. -/
theorem volume_bound (t : Trace) :
    volume t ≤ 4 + 6 * t.before.size + 3 * t.seeds.length +
      7 * arcCount t.before + 3 * arcCount t.after := by
  unfold volume
  split
  · rename_i sizes
    have filter (p : Edge → Bool) :
        ((edges t.before).filter p).length ≤ arcCount t.before :=
      Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (edge_count t.before))
    have back := filter (fun e => (outward t).contains e.1)
    have inside := filter (fun e => t.root e.1 == t.root e.2)
    simp only [List.length_range, List.length_map, witnesses, edge_count]
    have := search_bound t
    have := interior_le t
    omega
  · omega

end Yulang.UnifiedInference.SccProjection.Local
