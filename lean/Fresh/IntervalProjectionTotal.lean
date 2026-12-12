import Fresh.IntervalProjectionScan

/-! Sum projection work through every propagation round, including
    the last one on failure. The index can be any completed closure
    for each problem. Its construction is accounted for separately. -/
namespace Fresh.Interval.Indexed.Projection
open Refine Rigid.Memo
open Rigid (Labels fresh remaining decreases add_in)

def total (cost : Constraints → Nat) (v : Labels) (ns : List I) (cs : Constraints) : Nat :=
  let g := graph cs
  let p := scan v g
  if p.values.isNone then cost cs
  else
    let add := fresh ns g p.store.pending.eraseDups
    if _h : add = [] then cost cs else cost cs + total cost v ns (add ++ cs)
termination_by (remaining ns cs).length
decreasing_by exact decreases _h

variable {ns : List I} (v : Labels)

theorem total_bound {cs : Constraints} (cost : Constraints → Nat) (k : Nat)
    (each : ∀ ds, (nodes ds).length ≤ ns.length →
      cost ds ≤ ((nodes ds).length + 2 * (scan v (graph ds)).store.table.length) * k)
    (closed : ∀ x ∈ ns, parts x ⊆ ns) (sub : nodes cs ⊆ ns) :
    let r := run v ns cs
    total cost v ns cs ≤ (ns.length * r.rounds + 2 * r.expanded) * k := by
  have size := count_subset (nodes_nodup _) sub
  have head := Nat.le_trans (each cs size)
    (Nat.mul_le_mul_right k (Nat.add_le_add_right size _))
  rw [run,total]
  dsimp only
  split
  · simpa [charge] using head
  split
  · simpa [charge] using head
  next more =>
    have rest := total_bound cost k each closed (add_in (es :=
      (scan v (graph cs)).store.pending.eraseDups) closed sub)
    apply Nat.le_trans (Nat.add_le_add head rest)
    rw [← Nat.add_mul]
    apply Nat.mul_le_mul_right
    simp only [charge,Nat.mul_succ,Nat.mul_add]
    omega
termination_by (remaining ns cs).length
decreasing_by exact decreases (by assumption)

def readCount (idx : ∀ ds, Closed ds) (v : Labels) (ds : Constraints) :=
  ((requests v ds).map (reads (idx ds))).sum

def sortCount (idx : ∀ ds, Closed ds) (v : Labels) (ds : Constraints) :=
  ((requests v ds).map (sorts (idx ds))).sum

theorem cost (idx : ∀ ds, Closed ds) (cs : Constraints) :
    let n := (nodes cs).length
    let r := run v (nodes cs) cs
    let count := n * r.rounds + 2 * r.expanded
    total (readCount idx v) v (nodes cs) cs ≤ count * (2 * (n * n)) ∧
    total (sortCount idx v) v (nodes cs) cs ≤ count * (2 * n) := by
  have closed : ∀ x ∈ nodes cs, parts x ⊆ nodes cs := fun _ h => below_node h
  constructor
  · apply total_bound v _ _ _ closed (List.Subset.refl _)
    intro ds le
    have degree := (idx ds).bound.1
    refine Nat.le_trans (scan_cost (idx ds) v).1
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
    apply Nat.le_trans (Nat.add_le_add_left degree _)
    apply Nat.le_trans _ (Nat.mul_le_mul le le)
    cases (nodes ds).length <;> simp [Nat.mul_succ,Nat.succ_mul,Nat.add_comm]
  · apply total_bound v _ _ _ closed (List.Subset.refl _)
    intro ds le
    exact Nat.le_trans (scan_cost (idx ds) v).2
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le))

end Fresh.Interval.Indexed.Projection
