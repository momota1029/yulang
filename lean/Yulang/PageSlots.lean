import Std

/-! Filling reserved page references after pagination. A position can carry
the page, row, font, source and link destination. Widths are font units. -/
namespace Yulang.PageSlots

structure Slot (α : Type) where
  position : α
  target : Nat
  width : Nat

structure Printed (α : Type) where
  slot : Slot α
  number : Nat
  advance : Nat

variable {α : Type} (destination : Nat → Option Nat) (measure : α → Nat → Nat)

def fill (s : Slot α) : Option (Printed α) := do
  let page ← destination s.target
  let w := measure s.position (page + 1)
  if w ≤ s.width then some ⟨s, page + 1, w⟩ else none

def Valid (p : Printed α) : Prop :=
  (∃ page, destination p.slot.target = some page ∧ p.number = page + 1) ∧
  p.advance = measure p.slot.position p.number ∧ p.advance ≤ p.slot.width

theorem fill_iff (s : Slot α) (p : Printed α) :
    fill destination measure s = some p ↔ p.slot = s ∧ Valid destination measure p := by
  constructor
  · intro h
    cases hd : destination s.target with
    | none => simp [fill, hd] at h
    | some v =>
      simp [fill, hd] at h
      obtain ⟨fits, rfl⟩ := h
      exact ⟨rfl, ⟨v, hd, rfl⟩, rfl, fits⟩
  · rintro ⟨rfl, ⟨v, hd, hn⟩, hw, fits⟩
    cases p
    simp at hn hw fits ⊢
    subst_vars
    simp_all [fill]

/-- Exact success criterion. Projecting all the original slots recovers
the complete input sequence, including its positions and dimensions. -/
theorem layout_iff (xs : List (Slot α)) (ys : List (Printed α)) :
    xs.mapM (fill destination measure) = some ys ↔
    ys.map Printed.slot = xs ∧ ∀ p ∈ ys, Valid destination measure p := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons s xs ih =>
    cases ys with
    | nil => simp [List.mapM_cons, Option.bind_eq_some_iff]
    | cons y ys =>
      simp [List.mapM_cons, Option.bind_eq_some_iff, fill_iff, ih]
      simp [and_assoc, and_left_comm]


/-- The prefix implementation of the page height counts exactly the
attachments on lines [i,j), even across a cut inside a paragraph. -/
theorem attached_height (heights : List Nat) (i j : Nat) (h : i ≤ j) :
    (heights.take j).sum - (heights.take i).sum =
      ((heights.drop i).take (j-i)).sum := by
  have e : heights.take j = heights.take i ++ (heights.drop i).take (j-i) := by
    rw [← List.take_add, Nat.add_sub_of_le h]
  rw [e, List.sum_append, Nat.add_sub_cancel_left]

/-- A page is large enough exactly when the body ends at or above the
top of the bottom area and the latter fits inside the page. -/
theorem disjoint_iff (capacity body bottom : Nat) :
    body + bottom ≤ capacity ↔ bottom ≤ capacity ∧ body ≤ capacity - bottom := by
  omega
end Yulang.PageSlots
