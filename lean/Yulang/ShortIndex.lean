import Std

/-!
# Short indices with a full-width exception table

The owner is the physical port. Independent fields can use separate
tables, or pairs of the physical port and a field discriminator. A write
may leave a stale exception behind. Only the escape code consults it.
-/
namespace Yulang.ShortIndex

abbrev Slot (escape : Nat) := Fin (escape + 1)

/-- Zero represents absence. An index n fits directly iff n + 1 < escape. -/
def encode (escape : Nat) : Option Nat → Slot escape
  | none => ⟨0, by omega⟩
  | some n => ⟨min (n + 1) escape, by omega⟩

variable {escape : Nat} {Owner : Type}

def decode (slot : Slot escape) (saved : Option Nat) : Option Nat :=
  if slot.val = 0 then none
  else if slot.val = escape then saved
  else some (slot.val - 1)

theorem stale (slot : Slot escape) (short : slot.val ≠ escape) (x y : Option Nat) :
    decode slot x = decode slot y := by
  simp [decode, short]

structure Table (Owner : Type) (escape : Nat) where
  code : Owner → Slot escape
  saved : Owner → Option Nat

def Table.get (t : Table Owner escape) (i : Owner) : Option Nat :=
  decode (t.code i) (t.saved i)

def empty (Owner : Type) (escape : Nat) : Table Owner escape :=
  ⟨fun _ => encode escape none, fun _ => none⟩

theorem initial (i : Owner) : (empty Owner escape).get i = none := rfl

variable [DecidableEq Owner]

def replace {α : Type} (f : Owner → α) (i : Owner) (x : α) (j : Owner) : α :=
  if j = i then x else f j

def Table.put (t : Table Owner escape) (i : Owner) (x : Option Nat) : Table Owner escape :=
  let slot := encode escape x
  ⟨replace t.code i slot, if slot.val = escape then replace t.saved i x else t.saved⟩

variable (t : Table Owner escape) (i : Owner)

theorem other {j : Owner} (ne : j ≠ i) (x : Option Nat) :
    (t.put i x).code j = t.code j ∧ (t.put i x).saved j = t.saved j := by
  simp only [Table.put]
  split <;> simp [replace, ne]

theorem get_put (positive : 0 < escape) (x : Option Nat) :
    (t.put i x).get = replace t.get i x := by
  funext j
  by_cases h : j = i
  · subst j
    cases x with
    | none => simp [Table.get, Table.put, encode, decode, replace]
    | some n =>
      by_cases short : n + 1 < escape
      · simp [Table.get, Table.put, encode, decode, replace, Nat.min_eq_left (Nat.le_of_lt short), Nat.ne_of_lt short]
      · simp [Table.get, Table.put, encode, decode, replace, Nat.min_eq_right (Nat.le_of_not_gt short),
          Nat.ne_of_gt positive]
  · obtain ⟨a, b⟩ := other t i h x
    simp [Table.get, replace, h, a, b]

/-- Updating a wide value replaces its exception, even if the code
was already the escape code. A later direct value ignores that entry. -/
theorem wide_short (positive : 0 < escape) (n m : Nat) (wide : escape ≤ n + 1)
    (short : m + 1 < escape) :
    let u := (t.put i (some n)).put i (some m)
    u.saved i = some n ∧ u.get i = some m := by
  dsimp only
  rw [get_put _ _ positive]
  simp [Table.put, encode, Nat.min_eq_right wide, Nat.min_eq_left (Nat.le_of_lt short), Nat.ne_of_lt short, replace]

/-- Reusing a cleared physical port need not delete its old exception. -/
theorem clear (positive : 0 < escape) :
    (t.put i none).saved = t.saved ∧ (t.put i none).get i = none := by
  rw [get_put _ _ positive]
  simp [Table.put, encode, Nat.ne_of_lt positive, replace]

theorem replay (positive : 0 < escape) (writes : List (Owner × Option Nat)) :
    (writes.foldl (fun s p => s.put p.1 p.2) t).get =
      writes.foldl (fun f p => replace f p.1 p.2) t.get := by
  induction writes generalizing t with
  | nil => rfl
  | cons w ws ih => rw [List.foldl_cons, List.foldl_cons, ih, get_put _ _ positive]

/-- Each physical port can hold both an arrow and a list entry.
All payloads are unbounded naturals, including at the u32 cutoff. -/
theorem separate (t : Table (Nat × Bool) (2^32 - 1)) (p : Nat) (a b : Option Nat) :
    let u := (t.put (p, false) a).put (p, true) b
    u.get (p, false) = a ∧ u.get (p, true) = b := by
  have h : 0 < 2^32 - 1 := by decide
  simp [get_put _ _ h, replace]

theorem slots32 (n : Nat) :
    (encode (2^32 - 1) (some n)).val =
      if n ≤ 2^32 - 3 then n + 1 else 2^32 - 1 := by
  simp only [encode]
  split <;> omega

end Yulang.ShortIndex
