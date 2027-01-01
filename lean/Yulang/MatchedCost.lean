import Yulang.MatchedFrontier

/-!
# Every prefix of a coalesced path search has a linear bound

The logical pending list immediately after a pop can have duplicates.
The schedule chosen for the *next* read has at most one bit per port.
This matters for termination. Membership equivalence alone would let
a scheduler regenerate a second copy of a port at every read.
-/
namespace Yulang.UnifiedInference.SccProjection.Upper.MatchedFrontier
variable {g : Graph} {seed : Nat → Cap} {s r : State} {order : List Nat} {k : Nat}

private theorem erase (w : Nat → Nat) {i : Nat} {xs : List Nat} (h : i ∈ xs) :
    (xs.map w).sum = w i + ((xs.erase i).map w).sum := by
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    by_cases e : j = i
    · subst j
      simp
    have m : i ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm e)
    simp only [List.erase_cons_tail (by simpa using e : ¬(j == i) = true),
      List.map_cons,List.sum_cons]
    have := ih m
    omega

private theorem coalesce (w : Nat → Nat) {xs ys : List Nat}
    (distinct : ys.Nodup) (subset : ∀ i ∈ ys, i ∈ xs) :
    (ys.map w).sum ≤ (xs.map w).sum := by
  induction ys generalizing xs with
  | nil => simp
  | cons i ys ih =>
    obtain ⟨away, tail⟩ := List.nodup_cons.mp distinct
    rw [erase w (subset i List.mem_cons_self), List.map_cons, List.sum_cons]
    refine Nat.add_le_add_left (ih tail ?_) _
    intro j m
    have ne : j ≠ i := by rintro rfl; exact away m
    exact (List.mem_erase_of_ne ne).mpr (subset j (.tail _ m))

/-- A finite prefix, with no assumption that the remaining work terminates. -/
inductive Segment (g : Graph) : State → List Nat → State → Prop
  | stop {s : State} : Segment g s [] s
  | more {a : Array Cap} {xs : List Nat} {i : Nat} {rest order : List Nat} {r : State} :
      Schedule g xs (i :: rest) → (i :: rest).Nodup →
      Segment g (pop g a i rest) order r → Segment g ⟨a,xs⟩ (i :: order) r

theorem Segment.cost (run : Segment g s order r) (ok : Bounded g)
    (ready : Correct g seed s) (cheap : Cheap k s) (w : Nat → Nat) :
    (order.map w).sum + credit k w r ≤ credit k w s := by
  induction run with
  | stop => simp
  | @more a xs i rest order r plan unique _ ih =>
    have valid := plan.correct ready
    have le : credit k w ⟨a,i::rest⟩ ≤ credit k w ⟨a,xs⟩ :=
      Nat.add_le_add_right (coalesce w unique plan.subset) _
    obtain ⟨next,paid⟩ := decreasing ok valid (k := k) (fun j => cheap j) w
    have later := ih (valid.advance ok) next
    simp only [List.map_cons,List.sum_cons]
    omega

theorem prefix_bound (ok : Bounded g) (run : Segment g (initial g seed) order r)
    (low : Low k g seed) (w : Nat → Nat) :
    (order.map w).sum ≤ (k + 1) * ((List.range g.size).map w).sum :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _)
    (run.cost ok (start _ _) (start_cheap low) w)) (initial_credit low w)

/-- In particular no such schedule can take infinitely many steps. -/
theorem length_bound (ok : Bounded g) (run : Segment g (initial g seed) order r) :
    order.length ≤ 12 * g.size := by
  have ones (xs : List Nat) : (xs.map (fun _ => 1)).sum = xs.length := by
    induction xs <;> simp_all [Nat.add_comm]
  simpa only [ones, List.length_range] using prefix_bound ok run (all_low g seed) (fun _ => 1)

end Yulang.UnifiedInference.SccProjection.Upper.MatchedFrontier
