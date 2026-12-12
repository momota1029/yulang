import Fresh.IntervalMemoVisitCost

/-!
Combine all roots of a round and all propagation rounds. The number
of actual composite expansions is reported separately from the size
of the finite space. No reachability or satisfiability assumption is
required for the bounds.
-/
namespace Fresh.Interval.Rigid.Memo
open Refine

theorem collect_cost (v : Labels) (g : Graph) (xs : List I) (st : Store)
    (ok : Recorded g [] st) :
    let t := (collect v g st xs).store
    Recorded g [] t ∧ Visits st t xs.length := by
  induction xs generalizing st with
  | nil => exact ⟨ok,Nat.le_refl _⟩
  | cons a xs ih =>
    obtain ⟨ready,cost⟩ := visit_cost v g [] st (start g a) ok
    rw [collect]
    dsimp only
    split
    · refine ⟨ready,?_⟩
      simp only [Visits,List.length_cons] at cost ⊢
      omega
    · obtain ⟨done,rest⟩ := ih _ ready
      refine ⟨done,?_⟩
      simp only [Visits,List.length_cons] at cost rest ⊢
      omega

theorem scan_bound (v : Labels) (g : Graph) :
    let t := (scan v g).store
    (t.table.map Prod.fst).Nodup ∧
    t.table.length ≤ 4 ^ g.ns.length ∧
    t.visits ≤ (roots v g).length + 2 * t.table.length ∧
    t.pending.length ≤ 2 * g.ns.length * t.table.length := by
  obtain ⟨recorded,cost⟩ := collect_cost v g (roots v g) {}
    (by constructor <;> simp)
  have bound := count_subset recorded.unique recorded.inside
  rw [List.length_map,Graph.space_size] at bound
  exact ⟨recorded.unique,bound,by simpa [Visits,scan] using cost,recorded.equations⟩

structure Bound (n : Nat) (r : Report) : Prop where
  expanded : r.expanded ≤ 4^n * r.rounds
  visits : r.visits ≤ n * r.rounds + 2 * r.expanded
  equations : r.equations ≤ 2 * n * r.expanded

private theorem zero (n) (x) : Bound n {result := x} := by constructor <;> simp

theorem Bound.charge_scan {n : Nat} {r : Report} (tail : Bound n r) (v : Labels)
    (g : Graph) (size : g.ns.length ≤ n) : Bound n (charge (scan v g) r) := by
  obtain ⟨_,cap,work,eqs⟩ := scan_bound v g
  have len : (roots v g).length ≤ n := by
    unfold roots
    split
    · exact size
    · exact Nat.le_trans (List.length_filter_le _ _) size
  constructor
  · simp only [charge,Nat.mul_succ,Nat.add_comm (_ * r.rounds)]
    exact Nat.add_le_add (Nat.le_trans cap (Nat.pow_le_pow_right (by decide) size)) tail.expanded
  · have later := tail.visits
    simp only [charge,Nat.mul_succ]
    omega
  · simp only [charge,Nat.mul_add]
    exact Nat.add_le_add (Nat.le_trans eqs
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 size))) tail.equations

theorem run_bound (v : Labels) {ns : List I} {cs : Constraints}
    (closed : ∀ x ∈ ns, parts x ⊆ ns) (sub : nodes cs ⊆ ns) :
    let r := run v ns cs
    r.rounds ≤ (remaining ns cs).length + 1 ∧ Bound ns.length r := by
  have size : (graph cs).ns.length ≤ ns.length := count_subset (nodes_nodup cs) sub
  rw [run]
  dsimp only
  split
  · exact ⟨Nat.succ_le_succ (Nat.zero_le _),(zero _ _).charge_scan _ _ size⟩
  split
  · exact ⟨Nat.succ_le_succ (Nat.zero_le _),(zero _ _).charge_scan _ _ size⟩
  next more =>
    obtain ⟨rounds,cost⟩ := run_bound v closed (add_in (es :=
      (scan v (graph cs)).store.pending.eraseDups) closed sub)
    exact ⟨Nat.succ_le_succ (Nat.le_trans rounds (decreases more)),cost.charge_scan _ _ size⟩
termination_by (remaining ns cs).length
decreasing_by exact decreases (by assumption)

theorem bound (v : Labels) (cs : Constraints) :
    let n := (nodes cs).length
    let r := run v (nodes cs) cs
    r.rounds ≤ n*n+1 ∧ r.expanded ≤ 4^n * r.rounds ∧
      r.visits ≤ n*r.rounds + 2*r.expanded ∧ r.equations ≤ 2*n*r.expanded := by
  obtain ⟨rounds,h⟩ := run_bound v (fun _ m => below_node m) (List.Subset.refl (nodes cs))
  have square : (remaining (nodes cs) cs).length ≤ (nodes cs).length * (nodes cs).length := by
    unfold remaining
    apply Nat.le_trans (List.length_filter_le _ _)
    simp only [List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat,
      Nat.le_refl]
  exact ⟨Nat.le_trans rounds (Nat.succ_le_succ square),h.expanded,h.visits,h.equations⟩

end Fresh.Interval.Rigid.Memo
