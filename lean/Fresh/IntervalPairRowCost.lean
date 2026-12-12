import Fresh.IntervalPairRowGraph

/-! Charge outgoing edges to distinct expanded vertices. Scanning
    even the two complete pools is cubic in the number of subterms. -/
namespace Fresh.Interval.Rigid.Pair

theorem fanout {α β : Type} (f : α → List β) (k : Nat) (b : ∀ a, (f a).length ≤ k)
    (xs : List α) : (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (b x)

theorem graph_bound (v g) (ts rs : List Task)
    (lt : ts.length ≤ (pool g).length) (lr : rs.length ≤ (pool g).length) :
    let n := g.ns.length
    (ts.flatMap (rows v g)).length + (rs.flatMap (expand g)).length ≤
      n * (n+1) * (3*n+1) := by
  have a := Nat.le_trans (fanout _ _ (rows_bound v g) ts) (Nat.mul_le_mul_right _ lt)
  have b := Nat.le_trans (fanout _ _ (expand_bound g) rs) (Nat.mul_le_mul_right _ lr)
  rw [pool_size] at a b
  dsimp
  rw [show 3*g.ns.length+1 = 2*g.ns.length + (g.ns.length+1) by omega,Nat.mul_add]
  exact Nat.add_le_add a b

theorem Kernel.shared_bound {v g j} (h : Kernel v g j) {ts rs : List Task}
    (dt : ts.Nodup) (dr : rs.Nodup) (live : ∀ t ∈ ts, Starts g t)
    (hit : rs ⊆ ts.flatMap (rows v g)) :
    let n := g.ns.length
    (ts.flatMap (rows v g)).length + (rs.flatMap (expand g)).length ≤
      n * (n+1) * (3*n+1) := by
  apply graph_bound _ _ _ _ (count_subset dt (fun t m => (live t m).pool_mem))
  apply count_subset dr
  intro r m
  obtain ⟨t,p,q⟩ := List.mem_flatMap.mp (hit m)
  exact h.rows_pool (live t p) q

end Fresh.Interval.Rigid.Pair
