import Std

/-! Seed both copies with the same sorted prefix. A strict descending
    pair can instead merge directly by counting down from both ends. -/
namespace Turn

def seed (head tail : List Nat) := head ++ tail

theorem keepsTail (head tail : List Nat) :
    (seed head tail).drop head.length = tail := by
  simp [seed]

theorem keepPrefix (head tail : List Nat) {k : Nat} (h : k ≤ head.length) :
    (seed head tail).take k = head.take k := by
  exact List.take_append_of_le_length h

theorem permutation {head : List Nat} {r : Nat} (p : head.Perm (List.range r))
    (tail : List Nat) :
    (seed head tail).Perm (List.range r ++ tail) :=
  p.append_right tail

structure Down (r n i j k : Nat) : Prop where
  left : i ≤ r
  middle : r ≤ j
  right : j ≤ n
  count : i + j + k = r + n

variable {r n i j k : Nat}

theorem start (h : r ≤ n) : Down r n r n 0 := by
  constructor <;> omega

theorem left (h : Down r n i j k) (avail : i ≠ 0) :
    i - 1 < r ∧ Down r n (i - 1) j (k + 1) := by
  obtain ⟨_, _, _, _⟩ := h
  refine ⟨by omega, ?_⟩
  constructor <;> omega

theorem right (h : Down r n i j k) (more : k < n) (take : i = 0 ∨ j ≠ r) :
    r ≤ j - 1 ∧ j - 1 < n ∧ Down r n i (j - 1) (k + 1) := by
  obtain ⟨_, _, _, _⟩ := h
  refine ⟨by omega, by omega, ?_⟩
  constructor <;> omega

theorem earlier (h : Down r n i j k) (li : 0 < i) (rj : r < j) :
    i - 1 < j - 1 := by
  obtain ⟨_, _, _, _⟩ := h
  omega

theorem finished (h : Down r n i j n) : i = 0 ∧ j = r := by
  obtain ⟨_, _, _, _⟩ := h
  omega

#print axioms keepsTail
#print axioms keepPrefix
#print axioms permutation
#print axioms start
#print axioms left
#print axioms right
#print axioms earlier
#print axioms finished

end Turn
