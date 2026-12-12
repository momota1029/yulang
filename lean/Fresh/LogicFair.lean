import Fresh.LogicSplit

/-! Index the answers of productive searches, including infinite ones.
    A finite observation at index i assumes every earlier split has
    returned an answer. Indices start at zero. -/
namespace Fresh.Effect.Logic
variable {α : Type}

abbrev Stream (α : Type) := Nat → Option α

def tail (s : Nat → α) (i : Nat) := s (i+1)

def interleave (l r : Stream α) : Nat → Option α
  | 0 => (l 0).or (r 0)
  | i+1 => if (l 0).isSome then interleave r (tail l) i else r (i+1)

def Found (s : Stream α) (i : Nat) (x : α) :=
  s i = some x ∧ ∀ j, j < i → (s j).isSome

theorem Found.next {s : Stream α} {i x} (h : Found s (i+1) x) : Found (tail s) i x :=
  ⟨h.1,fun j lt => h.2 (j+1) (Nat.succ_lt_succ lt)⟩

theorem Found.shift {s r : Stream α} {i x}
    (head : (s 0).isSome) (h : Found (interleave r (tail s)) i x) :
    Found (interleave s r) (i+1) x := by
  constructor
  · rw [interleave,ite_eq_left head]; exact h.1
  · rintro (_|j) lt
    · cases e : s 0 <;> simp [e,interleave] at *
    · rw [interleave,ite_eq_left head]
      exact h.2 _ (Nat.lt_of_succ_lt_succ lt)

theorem exhausted {s : Stream α} (h : (s 0).isSome = false) (r) :
    interleave s r = r := by
  funext i
  cases e : s 0 with
  | some => simp [e] at h
  | none => cases i <;> simp [interleave,e]

theorem left {s : Stream α} {i x} (h : Found s i x) (r) :
    ∃ j, j ≤ 2*i ∧ Found (interleave s r) j x := by
  induction i generalizing s r with
  | zero => exact ⟨0,Nat.le_refl _,by simp [Found,interleave,h.1]⟩
  | succ i ih =>
    have first := h.2 0 (Nat.zero_lt_succ i)
    cases e : (r 0).isSome with
    | false =>
      refine ⟨i+1,by omega,Found.shift first ?_⟩
      rw [exhausted e]; exact h.next
    | true =>
      obtain ⟨j,le,w⟩ := ih h.next (tail r)
      exact ⟨j+2,by omega,Found.shift first (Found.shift e w)⟩

theorem right {s : Stream α} {i x} (h : Found s i x) (l : Stream α) :
    ∃ j, j ≤ 2*i+1 ∧ Found (interleave l s) j x := by
  cases e : (l 0).isSome with
  | false => rw [exhausted e]; exact ⟨i,by omega,h⟩
  | true =>
    obtain ⟨j,le,w⟩ := left h (tail l)
    exact ⟨j+1,by omega,Found.shift e w⟩

/-- Each row is one branch of a fair conjunction. Limit the number
    of rows, not the number of answers in any individual row. -/
def bindRows (rows : Nat → Stream α) : Nat → Stream α
  | 0 => fun _ => none
  | n+1 => interleave (rows 0) (bindRows (tail rows) n)

theorem diagonal {rows : Nat → Stream α} {i j x}
    (ans : Found (rows i) j x) (d) (mem : i < d) :
    ∃ k, k+1 ≤ 2^i * (2*j+1) ∧ Found (bindRows rows d) k x := by
  induction i generalizing rows d with
  | zero =>
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨k,le,w⟩ := left ans (bindRows (tail rows) d)
      exact ⟨k,by simp [le],w⟩
  | succ i ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨k,le,w⟩ := ih (rows := tail rows) ans d (Nat.lt_of_succ_lt_succ mem)
      obtain ⟨m,b,v⟩ := right w (rows 0)
      refine ⟨m,?_,v⟩
      rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
      omega

end Fresh.Effect.Logic
