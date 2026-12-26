import Std

/-! Local operations for agglomeration and agreement of partitions.
    Heights and formulas below are interpreted in exact arithmetic. -/
namespace Yulang.Statistics.Clustering

-- An indexed source receives just the strict upper triangle. The
-- symmetric extension never evaluates a diagonal using the source.
def indexed (d : Nat → Nat → Nat) (i j : Nat) :=
  if i = j then 0 else if i < j then d i j else d j i

theorem indexed_diag (d : Nat → Nat → Nat) (i : Nat) :
    indexed d i i = 0 := by simp [indexed]

theorem indexed_pair (d : Nat → Nat → Nat) (i j n : Nat)
    (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    ∃ a b, a < b ∧ b < n ∧ indexed d i j = d a b ∧ indexed d j i = d a b := by
  by_cases h : i < j
  · exact ⟨i, j, h, hj, by simp [indexed, hne, h],
      by simp [indexed, Ne.symm hne, Nat.not_lt.mpr (Nat.le_of_lt h)]⟩
  · have rev : j < i := by omega
    exact ⟨j, i, rev, hi, by simp [indexed, hne, h], by simp [indexed, Ne.symm hne, rev]⟩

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

-- One step of farthest-first traversal. A new landmark can only
-- reduce the nearest distance. This also covers coincident points.
theorem landmark_insert (d : Nat → Nat) (ids : List Nat) (old i : Nat)
    (h : attains d ids old) :
    attains d (i :: ids) (min old (d i)) := by
  obtain ⟨lower, j, hj, eq⟩ := h
  constructor
  · intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · omega
    · have := lower k hk
      omega
  · by_cases more : old ≤ d i
    · exact ⟨j, by simp [hj], by omega⟩
    · exact ⟨i, by simp, by omega⟩

theorem landmark_cover (d : Nat → Nat → Nat) (cost : Nat → Nat)
    (left ids : List Nat) (i : Nat)
    (closest : ∀ j ∈ left, attains (d j) ids (cost j))
    (chosen : i ∈ left) (far : ∀ j ∈ left, cost j ≤ cost i) :
    (∀ j ∈ left, min (cost j) (d j i) ≤ cost i) ∧
    (∀ k ∈ ids, cost i ≤ d i k) :=
  ⟨fun j hj => Nat.le_trans (Nat.min_le_left _ _) (far j hj), (closest i chosen).1⟩

-- Doubled numbers of reads for m anchors and n other points. The
-- untouched pairs are precisely the pairs between two other points.
theorem landmark_reads (m n : Nat) :
    m*(m-1)+2*m*n+n*(n-1) = (m+n)*(m+n-1) := by
  rw [pairs]
  omega

-- The scan for the next landmark skips precisely the chosen points.
theorem landmark_scan (m n : Nat) :
    m*(m-1)+2*m*(n+1)+2*n = (m+1)*m+2*(m+1)*n := by
  cases m <;> simp <;> grind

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

-- In a divisive split, moving a point reassigns one distance in each
-- remaining row. The total is invariant. The difference of the two
-- updated means can be compared using their common denominator.
theorem split_move (rest splinter d : R) :
    (rest - d) + (splinter + d) = rest + splinter := by grind

theorem split_difference (rest splinter d a b u v : R)
    (left : a*u = rest - d) (right : b*v = splinter + d) :
    a*b*(u-v) = b*(rest-d) - a*(splinter+d) := by
  rw [← left, ← right]
  grind

-- For equal heights, the reversed list presents the right gap first
-- to a stable sort. The last cuts to survive are the leftmost ones.
theorem gap_order (n i j : Nat) (before : i < j) (bound : j < n-1) :
    n-2-j < n-2-i := by omega

-- Joining two adjacent intervals by their ends exposes the outer
-- indices used for subsequent joins.
theorem joined_ends (start gap a b : Nat) (left : start+a = gap+1) (right : 0 < b) :
    gap+1-a = start ∧ gap+b+1 = start+(a+b) ∧ gap < gap+b := by omega

theorem gap_count (n k above tied : Nat) (hk : 1 ≤ k) (ha : above < k)
    (ht : k ≤ above+tied+1) (hn : above+tied < n) :
    k-1-above ≤ tied ∧ above+(k-1-above) = k-1 ∧ k ≤ n := by omega

-- Contiguous leaf ranges of the children exactly tile the parent.
theorem leaf_range (i start a b : Nat) :
    (start ≤ i ∧ i < start+a+b) ↔
    (start ≤ i ∧ i < start+a) ∨ (start+a ≤ i ∧ i < start+a+b) := by omega

end Yulang.Statistics.Clustering
