import Std

/-! Local operations for agglomeration and agreement of partitions.
    Heights and formulas below are interpreted in exact arithmetic. -/
namespace Yulang.Statistics.Clustering

-- Cutting a dendrogram at a later stage composes the old assignments
-- with a relabelling. Two leaves of a cluster cannot become separated.
theorem coarsen (labels : I → J) (next : J → K) (i j : I)
    (same : labels i = labels j) : (next ∘ labels) i = (next ∘ labels) j :=
  congrArg next same

-- Within-pair counts when disjoint groups of sizes a and b are joined.
-- The left side counts ordered pairs, hence twice the cross-product.
theorem pairs (a b : Nat) :
    (a+b)*(a+b-1) = a*(a-1) + b*(b-1) + 2*a*b := by
  cases a <;> cases b <;> simp <;> grind

variable {R : Type} [Lean.Grind.CommRing R]

-- For average linkage, pool the cross sums of the two old clusters.
theorem average (a b x y u v d : R) (first : a*x = u) (second : b*y = v)
    (merge : (a+b)*d = a*x+b*y) : (a+b)*d = u+v := by
  rw [merge, first, second]

-- For Ward distances, l, r, h and d are squared distances. This form
-- of the update displays its increment over the smaller input l.
theorem ward (a b c l r h d : R)
    (merge : (a+b+c)*d = (a+c)*l+(b+c)*r-c*h) :
    (a+b+c)*(d-l) = (b+c)*(r-l)+c*(l-h) := by grind

-- Equal new and old labels contribute a pair agreement, independent
-- of the names given to the classes.
theorem relabel (f : I → J) (g : I → K) (p : J → A) (q : K → B)
    (hp : Function.Injective p) (hq : Function.Injective q) (x y : I) :
    ((p (f x) = p (f y)) ↔ (q (g x) = q (g y))) ↔
    ((f x = f y) ↔ (g x = g y)) := by
  simp [hp.eq_iff, hq.eq_iff]

-- Pair totals: both, same only in the first, same only in the second,
-- and neither. Subtracting the two kinds of errors gives the Rand numerator.
theorem rand (both onlyA onlyB neither : R) :
    both + onlyA + onlyB + neither - ((both+onlyA) + (both+onlyB) - 2*both) =
    both + neither := by grind

-- For one observation, the fallback is needed only when its nearest
-- representative leaves. Distances here are exact nonnegative integers.
def attains (d : Nat → Nat) (ids : List Nat) (cost : Nat) : Prop :=
  (∀ j ∈ ids, cost ≤ d j) ∧ ∃ j ∈ ids, cost = d j

theorem medoid_swap (d : Nat → Nat) (ids : List Nat) (winner out incoming backup : Nat)
    (own : winner ∈ ids) (best : ∀ j ∈ ids, d winner ≤ d j)
    (fallback : out = winner → attains d (ids.filter (· != out)) backup) :
    attains d (incoming :: ids.filter (· != out))
      (min (d incoming) (if out = winner then backup else d winner)) := by
  have h : attains d (ids.filter (· != out)) (if out = winner then backup else d winner) := by
    split
    · exact fallback ‹_›
    · constructor
      · intro j hj
        exact best j (List.mem_filter.mp hj).1
      · refine ⟨winner, ?_, rfl⟩
        simp [own, Ne.symm ‹out ≠ winner›]
  generalize (if out = winner then backup else d winner) = c at h ⊢
  obtain ⟨lower, i, hi, cost⟩ := h
  constructor
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · omega
    · have := lower j hj
      omega
  · by_cases small : d incoming ≤ c
    · exact ⟨incoming, by simp, by omega⟩
    · exact ⟨i, by simp [hi], by omega⟩

-- Each entry records the owner, the cost with the candidate added,
-- and the cost if that owner is also removed. The shared term is
-- computed once per candidate, the correction once per owner.
theorem medoid_total (out : Nat) (rows : List (Nat × R × R)) :
    (rows.map (fun r => if out = r.1 then r.2.2 else r.2.1)).sum =
    (rows.map (fun r => r.2.1)).sum +
    (rows.map (fun r => if out = r.1 then r.2.2 - r.2.1 else 0)).sum := by
  induction rows with
  | nil => simp; grind
  | cons r rows ih =>
    simp only [List.map_cons, List.sum_cons]
    split <;> grind

-- Map a sample index past a reserved medoid when drawing a CLARA
-- sample without replacement from the remaining positions.
def skipReserved (reserved rank : Nat) := if rank < reserved then rank else rank+1

theorem skip_reserved (reserved rank n : Nat) (h : rank < n) :
    skipReserved reserved rank ≠ reserved ∧ skipReserved reserved rank < n + 1 := by
  unfold skipReserved
  split <;> omega

theorem skip_strict (reserved i j : Nat) (h : i < j) :
    skipReserved reserved i < skipReserved reserved j := by
  unfold skipReserved
  split <;> split <;> omega

end Yulang.Statistics.Clustering
