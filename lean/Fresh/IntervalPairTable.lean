import Fresh.IntervalPairWitness
import Fresh.IntervalPairCost
import Fresh.IntervalProjectionScan

/-! The prepared graph can be reindexed. Its node and edge order
    need not agree with the reference graph. -/
namespace Fresh.Interval.Rigid.Pair
open Refine

variable {v : Labels} {cs : Constraints} {g : Graph}

theorem reindex (ok : prepare v cs = some g) :
    Memo.Extends g (graph g.edges) ∧ Memo.Extends (graph g.edges) g := by
  obtain ⟨hit,rfl⟩ := prepare_some ok
  have h := index_kernel hit
  have back : nodes (index v cs).edges ⊆ nodes cs := by
    intro x m
    rw [nodes,List.mem_eraseDups,List.mem_flatMap] at m
    obtain ⟨⟨a,b⟩,p,q⟩ := m
    obtain ⟨l,r⟩ := index_ends v cs a b p
    exact (List.mem_append.mp q).elim (fun z => below_node l z) (fun z => below_node r z)
  exact ⟨⟨Policy.nodes_mono (index_kept _ _),kept _⟩,h.close back (List.Subset.refl _)⟩

theorem node_count (ok : prepare v cs = some g) :
    (nodes g.edges).length = g.ns.length ∧ g.ns.length = (nodes cs).length := by
  obtain ⟨lr,rl⟩ := reindex ok
  obtain ⟨_,rfl⟩ := prepare_some ok
  exact ⟨Nat.le_antisymm (count_subset (nodes_nodup _) rl.nodes)
    (count_subset (nodes_nodup cs) lr.nodes),rfl⟩

theorem table_bound (ok : prepare v cs = some g) (c : Indexed.Closed g.edges) :
    let n := (nodes cs).length
    g.edges.length ≤ 2*n*n ∧ c.g.done.length ≤ n*(n-1) ∧
      c.s.trials ≤ 2*n*n + n*(n-1)*(n+1) := by
  have size := (node_count ok).1.trans (node_count ok).2
  have bound := c.bound
  rw [size] at bound
  have len : g.edges.length ≤ 2 * (nodes cs).length * (nodes cs).length := by
    obtain ⟨_,rfl⟩ := prepare_some ok
    exact Nat.le_trans (List.length_filterMap_le _ _) (compute_bound v cs).1
  exact ⟨len,bound.1,Nat.le_trans bound.2 (Nat.add_le_add len (Nat.mul_le_mul_right _ bound.1))⟩

theorem root_built (ok : prepare v cs = some g) (i) :
    Built v (graph g.edges) ((graph g.edges).span (.hole i)) (decode v g i) := by
  obtain ⟨lr,rl⟩ := reindex ok
  apply Memo.transport lr rl (lr.span _) (rl.span _)
  have d := ready ok
  obtain ⟨hit,rfl⟩ := prepare_some ok
  unfold decode
  split
  next m => exact (index_kernel hit).built ((index_kernel hit).valid m) (d _ m)
  next no =>
    change ((index v cs).span (.hole i)).hi = []
    cases eq : ((index v cs).span (.hole i)).hi with
    | nil => rfl
    | cons a as =>
      have e := ((span_hi (index v cs) (.hole i) a).mp (by simp [eq])).2.2
      exact False.elim (no (index_ends v cs _ _ e).1)

end Fresh.Interval.Rigid.Pair
