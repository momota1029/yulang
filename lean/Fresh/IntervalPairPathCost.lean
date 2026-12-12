import Fresh.IntervalPairPath

/-! Traversal work depends on the requested path and distinct
    subterms, even when expanding every branch would be exponential. -/
namespace Fresh.Interval.Rigid.Pair
open Refine Indexed.Projection

private theorem sum_bound (qs : List Request) (f : Request → Nat) (k)
    (bound : ∀ q, f q ≤ k) :
    (qs.map f).sum ≤ qs.length * k := by
  induction qs with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (bound _)

theorem log_cost {ds} (c : Indexed.Closed ds) (qs : List Request) :
    let n := (nodes ds).length
    (qs.map (reads c)).sum ≤ qs.length * (2 * (n*n)) ∧
    (qs.map (sorts c)).sum ≤ qs.length * (2 * n) := by
  dsimp
  constructor
  · apply sum_bound
    intro q
    have side (u xs) : (entries c u xs).length ≤ (nodes ds).length * (nodes ds).length := by
      apply Nat.le_trans (entries_bound _ _ _)
      apply Nat.le_trans (Nat.add_le_add (keys_bound _ _).2 c.bound.1)
      cases (nodes ds).length <;> simp [Nat.mul_succ,Nat.succ_mul,Nat.add_comm]
    rw [Nat.two_mul]
    exact Nat.add_le_add (side _ _) (side _ _)
  · apply sum_bound
    intro q
    rw [Nat.two_mul]
    exact Nat.add_le_add (rigid_bound _ _ _).2 (rigid_bound _ _ _).2

theorem path_cost {v cs g} (ok : prepare v cs = some g)
    (c : Indexed.Closed g.edges) (i path) :
    let n := (nodes cs).length
    let cap := min (path.length+1) (n*(n+1)+1)
    let qs := (inspect c v (seed (.hole i)) path).log
    qs.length ≤ cap ∧
    (qs.map (reads c)).sum ≤ cap * (2 * (n*n)) ∧
    (qs.map (sorts c)).sum ≤ cap * (2 * n) := by
  have bound := (inspect_correct (c := c) (q := seed (.hole i)) (x := decode v g i)
    (by rw [root_eq]; exact root_built ok i) path).2
  have size := node_count ok
  have depth := depth_decode v g i
  rw [heightLimit,size.2] at depth
  have count : (inspect c v (seed (.hole i)) path).log.length ≤
      min (path.length+1) ((nodes cs).length*((nodes cs).length+1)+1) := by omega
  have h := log_cost c (inspect c v (seed (.hole i)) path).log
  dsimp only at h
  rw [size.1,size.2] at h
  exact ⟨count,Nat.le_trans h.1 (Nat.mul_le_mul_right _ count),
    Nat.le_trans h.2 (Nat.mul_le_mul_right _ count)⟩

end Fresh.Interval.Rigid.Pair
