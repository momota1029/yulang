import Yulang.SccLocal

/-! A kernel-reducible alternative to a hash-set traversal. A natural
number records the visited indices. Sweep the internal edges in both
orders, stopping at a fixed point. Every incomplete round discovers
at least one new vertex. -/
namespace Yulang.UnifiedInference.SccProjection.Kernel

open Components (Edge)

def mask : List Nat → Nat
  | [] => 0
  | i :: rest => (1 <<< i) ||| mask rest

theorem bit_mask (xs : List Nat) (i : Nat) : (mask xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [mask, Nat.zero_testBit]
  | cons j xs ih =>
    simp only [mask, Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_two_pow,
      Bool.or_eq_true_iff, decide_eq_true_eq, ih, List.mem_cons, eq_comm (a := j)]

private def visit (m : Nat) (e : Edge) :=
  if m.testBit e.1 then m ||| (1 <<< e.2) else m

private theorem visit_iff (m : Nat) (e : Edge) (i : Nat) :
    (visit m e).testBit i = true ↔ m.testBit i = true ∨ m.testBit e.1 = true ∧ i = e.2 := by
  unfold visit
  split <;> simp [*, Nat.testBit_or, Nat.testBit_two_pow, Nat.one_shiftLeft, eq_comm (a := e.2)]

private def scan (es : List Edge) (m : Nat) := es.foldl visit m

private theorem keep (es : List Edge) (m i : Nat) (h : m.testBit i) :
    (scan es m).testBit i := by
  induction es generalizing m with
  | nil => exact h
  | cons e es ih => exact ih _ ((visit_iff _ e i).mpr (.inl h))

private theorem added (es : List Edge) (m i j : Nat) (edge : (i, j) ∈ es)
    (seen : m.testBit i) : (scan es m).testBit j := by
  induction es generalizing m with
  | nil => cases edge
  | cons e es ih =>
    rcases List.mem_cons.mp edge with rfl | mem
    · exact keep es (visit m (i, j)) j ((visit_iff _ _ _).mpr (.inr ⟨seen, rfl⟩))
    · exact ih _ mem ((visit_iff _ e i).mpr (.inl seen))

private theorem preserves (es : List Edge) (m : Nat) {P : Nat → Prop}
    (closed : ∀ i j, (i, j) ∈ es → P i → P j) (valid : ∀ i, m.testBit i → P i) :
    ∀ i, (scan es m).testBit i → P i := by
  induction es generalizing m with
  | nil => exact valid
  | cons e es ih =>
    apply ih (visit m e) (fun i j h => closed i j (.tail _ h))
    intro i mem
    rcases (visit_iff _ _ _).mp mem with old | ⟨seen, rfl⟩
    · exact valid i old
    · exact closed _ _ (.head _) (valid _ seen)

private def rounds (es : List Edge) : Nat → Nat → Nat
  | 0, m => m
  | k+1, m =>
    let more := scan es m
    if more == m then m else rounds es k more

private theorem invariant (es : List Edge) (k m : Nat) {P : Nat → Prop}
    (closed : ∀ i j, (i, j) ∈ es → P i → P j) (valid : ∀ i, m.testBit i → P i) :
    ∀ i, (rounds es k m).testBit i → P i := by
  induction k generalizing m with
  | zero => exact valid
  | succ k ih =>
    rw [rounds]
    split
    · exact valid
    · exact ih _ (preserves es m closed valid)

private theorem retain (es : List Edge) (k m i : Nat) (seen : m.testBit i) :
    (rounds es k m).testBit i := by
  induction k generalizing m with
  | zero => exact seen
  | succ k ih =>
    rw [rounds]
    split
    · exact seen
    · exact ih _ (keep es m i seen)

private def pending (n m : Nat) := (List.range n).filter fun i => !m.testBit i

private theorem progress (es : List Edge) (m i j n : Nat) (edge : (i, j) ∈ es)
    (bound : j < n) (hit : m.testBit i) (miss : ¬ m.testBit j) :
    (pending n (scan es m)).length < (pending n m).length := by
  have eq : ((pending n m).filter fun k => !(scan es m).testBit k) = pending n (scan es m) := by
    rw [pending, List.filter_filter]
    apply List.filter_congr
    intro k _
    by_cases h : m.testBit k
    · simp [h, keep es m k h]
    · simp [h]
  have sub : (pending n (scan es m)).Sublist (pending n m) := eq ▸ List.filter_sublist
  apply Nat.lt_of_not_ge
  intro le
  have old : j ∈ pending n m := by simp [pending, bound, miss]
  rw [← sub.eq_of_length_le le] at old
  simp [pending, added es m i j edge hit] at old

private theorem complete (es : List Edge) (n k m : Nat)
    (valid : ∀ i j, (i, j) ∈ es → j < n) (fuel : (pending n m).length ≤ k) :
    ∀ i j, (i, j) ∈ es → (rounds es k m).testBit i → (rounds es k m).testBit j := by
  induction k generalizing m with
  | zero =>
    intro i j edge seen
    by_cases hit : m.testBit j
    · exact hit
    · have := progress es m i j n edge (valid i j edge) seen hit
      omega
  | succ k ih =>
    rw [rounds]
    split
    · rename_i eq
      intro i j edge seen
      have new := added es m i j edge seen
      rwa [beq_iff_eq.mp eq] at new
    · by_cases closed : ∀ i j, (i, j) ∈ es → m.testBit i → m.testBit j
      · have subset := invariant es k (scan es m) closed (preserves es m closed (fun _ => id))
        intro i j edge seen
        exact retain es k _ _ (keep es m _ (closed i j edge (subset i seen)))
      · simp only [Classical.not_forall] at closed
        obtain ⟨i, j, edge, hit, miss⟩ := closed
        have := progress es m i j n edge (valid i j edge) hit miss
        exact ih _ (by omega)

/-- Both orders cover the same edges. Scanning both makes ascending
and descending chains propagate within the same round. -/
def close (n : Nat) (es : List Edge) (ss : List Nat) : Nat :=
  rounds (es ++ es.reverse) n (mask ss)

theorem close_iff {g : Graph} {es : List Edge} (valid : Bounded g)
    (edges : ∀ i j, (i, j) ∈ es ↔ j ∈ next g i) (ss : List Nat) (j : Nat) :
    (close g.size es ss).testBit j = true ↔ ∃ s ∈ ss, Path g s j := by
  let both := es ++ es.reverse
  have same (i j) : (i, j) ∈ both ↔ j ∈ next g i := by simp [both, edges]
  constructor
  · refine invariant both _ _ (P := fun x => ∃ s ∈ ss, Path g s x) ?_ ?_ j
    · rintro i k edge ⟨s, mem, path⟩
      exact ⟨s, mem, .step path ((same i k).mp edge)⟩
    · exact fun i hit => ⟨i, (bit_mask _ _).mp hit, .start⟩
  · rintro ⟨s, mem, path⟩
    have done := complete both g.size g.size (mask ss)
      (fun i k edge => valid ((same i k).mp edge))
      (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range))
    induction path with
    | start => exact retain both _ _ _ ((bit_mask _ _).mpr mem)
    | step _ edge ih => exact done _ _ ((same _ _).mpr edge) ih

end Yulang.UnifiedInference.SccProjection.Kernel
