import Std

/-! Orbit indexing for deterministic finite updates. The history is the
    sequence of visited states, starting with the seed at time zero. -/
namespace Orbit

variable {X : Type} (step : X → X) (seed : X)

def state : Nat → X
  | 0 => seed
  | n + 1 => step (state n)

def index (i j n : Nat) : Nat := j + (n - i) % (i - j)

theorem index_bounds {i j : Nat} (lt : j < i) (n : Nat) :
    j ≤ index i j n ∧ index i j n < i :=
  ⟨Nat.le_add_right _ _, Nat.add_lt_of_lt_sub' (Nat.mod_lt _ (Nat.sub_pos_of_lt lt))⟩

theorem shift {i j : Nat} (same : state step seed i = state step seed j) (k : Nat) :
    state step seed (i + k) = state step seed (j + k) := by
  induction k with
  | zero => exact same
  | succ k ih => exact congrArg step ih

/-- No minimality assumption on the duplicate pair is necessary. -/
theorem lookup {i j : Nat} (lt : j < i) (same : state step seed i = state step seed j)
    {n : Nat} (reached : i ≤ n) : state step seed n = state step seed (index i j n) := by
  have periods (r q : Nat) :
      state step seed (j + r + (i - j) * q) = state step seed (j + r) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, show j + r + ((i - j) * q + (i - j)) = i + (r + (i - j) * q) by omega,
          shift step seed same, ← Nat.add_assoc, ih]
  rw [← Nat.add_sub_cancel' reached]
  unfold index
  rw [Nat.add_sub_cancel_left, shift step seed same]
  exact (congrArg (fun t => state step seed (j + t))
      (Nat.mod_add_div (n - i) (i - j)).symm).trans (by
        rw [← Nat.add_assoc]
        exact periods _ _)

-- Split the containing list at a witness rather than choosing an equality test.
private theorem length_bound {xs ys : List X}
    (unique : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    obtain ⟨l, r, rfl⟩ := List.append_of_mem (sub List.mem_cons_self)
    have left : xs ⊆ l ++ r := by
      intro y hy
      have h := sub (List.mem_cons_of_mem x hy)
      have ne : y ≠ x := fun e => fresh (e ▸ hy)
      simpa only [List.mem_append, List.mem_cons, ne, false_or] using h
    have h := ih rest left
    rw [List.length_append] at h
    rw [List.length_cons, List.length_append, List.length_cons, ← Nat.add_assoc]
    exact Nat.succ_le_succ h

/-- A collision must occur by step 2 ^ w. Duplicate-free histories have
    length at most the number of possible w-bit states. -/
theorem collision {w : Nat} (history : Nat → Fin (2 ^ w)) :
    ∃ i j, j < i ∧ i ≤ 2 ^ w ∧ history i = history j := by
  let visited := (List.range (2 ^ w + 1)).map history
  have len : visited.length = 2 ^ w + 1 := by simp [visited]
  suffices ∃ i j : Fin (2 ^ w + 1), j.val < i.val ∧ history i.val = history j.val by
    obtain ⟨i, j, lt, same⟩ := this
    exact ⟨i.val, j.val, lt, Nat.le_of_lt_succ i.isLt, same⟩
  apply Decidable.byContradiction
  intro h
  have distinct : visited.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro j i _ hi lt same
    have hi' : i < 2 ^ w + 1 := len ▸ hi
    simp only [visited, List.getElem_map, List.getElem_range] at same
    exact h ⟨⟨i, hi'⟩, ⟨j, Nat.lt_trans lt hi'⟩, lt, same.symm⟩
  have bound := length_bound distinct
    (show visited ⊆ List.finRange (2 ^ w) from fun {x} _ => List.mem_finRange x)
  rw [len, List.length_finRange] at bound
  exact Nat.not_succ_le_self _ bound

/-- One bounded prefix suffices for every requested count, including
    those before entry into the cycle. -/
theorem bounded_lookup {w : Nat} (f : Fin (2 ^ w) → Fin (2 ^ w)) (x : Fin (2 ^ w)) :
    ∃ i j, j < i ∧ i ≤ 2 ^ w ∧ ∀ n,
      let k := if n < i then n else index i j n
      k < i ∧ state f x n = state f x k := by
  obtain ⟨i, j, lt, bound, same⟩ := collision (state f x)
  refine ⟨i, j, lt, bound, ?_⟩
  intro n
  dsimp only
  split
  · exact ⟨by assumption, rfl⟩
  · exact ⟨(index_bounds lt n).2, lookup f x lt same (Nat.le_of_not_lt (by assumption))⟩

#print axioms index_bounds
#print axioms shift
#print axioms lookup
#print axioms length_bound
#print axioms collision
#print axioms bounded_lookup

end Orbit
