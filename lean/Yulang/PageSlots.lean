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

/- Physical destinations stay zero-based even when the printed
number of the first page is chosen by a template. -/
variable (first : Nat)

def fill (s : Slot α) : Option (Printed α) := do
  let page ← destination s.target
  let w := measure s.position (first + page)
  if w ≤ s.width then some ⟨s, first + page, w⟩ else none

def Valid (p : Printed α) : Prop :=
  (∃ page, destination p.slot.target = some page ∧ p.number = first + page) ∧
  p.advance = measure p.slot.position p.number ∧ p.advance ≤ p.slot.width

theorem fill_iff (s : Slot α) (p : Printed α) :
    fill destination measure first s = some p ↔ p.slot = s ∧ Valid destination measure first p := by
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
    xs.mapM (fill destination measure first) = some ys ↔
    ys.map Printed.slot = xs ∧ ∀ p ∈ ys, Valid destination measure first p := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons s xs ih =>
    cases ys with
    | nil => simp [List.mapM_cons, Option.bind_eq_some_iff]
    | cons y ys =>
      simp [List.mapM_cons, Option.bind_eq_some_iff, fill_iff, ih]
      simp [and_assoc, and_left_comm]


/-- After a tentative pagination, an automatic reservation may grow.
    A changed destination on the next pass cannot shrink the slot. -/
def widen (s : Slot α) (page : Nat) : Slot α :=
  { s with width := max s.width (measure s.position (first + page)) }

theorem widen_progress (s : Slot α) (page : Nat)
    (h : destination s.target = some page) :
    (widen measure first s page).width ≥ s.width ∧
    ((widen measure first s page).width > s.width ↔
      fill destination measure first s = none) := by
  simp [widen, fill, h, Option.bind]
  omega

theorem stable_fits (s : Slot α) (page : Nat)
    (h : destination s.target = some page)
    (stable : (widen measure first s page).width = s.width) :
    ∃ p, fill destination measure first s = some p ∧ Valid destination measure first p := by
  have fits : measure s.position (first + page) ≤ s.width := by
    unfold widen at stable
    simp at stable
    omega
  exact ⟨⟨s, first + page, _⟩, (fill_iff ..).mpr ⟨rfl, ⟨page, h, rfl⟩, rfl, fits⟩,
    ⟨page, h, rfl⟩, rfl, fits⟩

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
/-- Page parity changes the origin, not the width available to the
line breaker. All lengths are expressed in a common integer unit. -/
def margins (inner outer number : Nat) :=
  if number % 2 = 1 then (inner, outer) else (outer, inner)

theorem spread (inner outer page : Nat) :
    margins inner outer (first + page + 1) = (margins inner outer (first + page)).swap ∧
    (margins inner outer (first + page)).1 + (margins inner outer (first + page)).2 =
      inner + outer := by
  unfold margins
  rw [Nat.add_mod (first + page) 1 2]
  rcases Nat.mod_two_eq_zero_or_one (first + page) with e | e <;> simp [e, Nat.add_comm outer inner]

/-- First heading for the running head, last heading for the next
page. An empty page of marks preserves the previous value. -/
def heads (previous : α) (marks : List α) :=
  (marks.headD previous, marks.getLast?.getD previous)

theorem heads_append (previous : α) (xs ys : List α) :
    heads previous (xs ++ ys) =
      (if xs.isEmpty then (heads previous ys).1 else (heads previous xs).1,
       (heads (heads previous xs).2 ys).2) := by
  apply Prod.ext
  · cases xs <;> simp [heads]
  · simp [heads, List.getLast?_append]

end Yulang.PageSlots
