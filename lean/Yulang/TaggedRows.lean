import Yulang.OptionalRows

/-!
# Storing constructor paths in a loop (§4.1, §4b.1, §6.5)

A recipe records the exact outer-to-inner constructor path and a layout
for its last payload, when present. A nullary constructor contributes no
slot. Each write freezes one packet with the index of its recipe. A later
read must see the same recipe at that index.

The payload is a resolved first-order value. Register allocation, coverage
of the collected alternatives, and the compiler's identification of the
prelude tags are assumptions at this boundary.
-/
namespace Yulang.TaggedRows
open CaseValues

variable {F : Type}

inductive Key where
  | prelude (tag : Nat)
  | nominal (owner tag : Nat)
  deriving DecidableEq, Repr

def enclose : List Key → Value F → Value F
  | [], v => v
  | .prelude tag :: ks, v => .variant tag (enclose ks v)
  | .nominal owner tag :: ks, v => .nominal owner tag (enclose ks v)

theorem append (xs ys : List Key) (v : Value F) :
    enclose (xs ++ ys) v = enclose xs (enclose ys v) := by
  induction xs with
  | nil => rfl
  | cons k xs ih => cases k <;> simp [enclose, ih]

theorem injective (ks : List Key) (x y : Value F) :
    enclose ks x = enclose ks y ↔ x = y := by
  induction ks with
  | nil => rfl
  | cons k ks ih => cases k <;> simp [enclose, ih]

theorem options (n : Nat) (v : Value F) :
    enclose (List.replicate n (.prelude 1)) v = OptionInputs.wrap n v := by
  induction n <;> simp_all [List.replicate_succ, enclose, OptionInputs.wrap, OptionInputs.just]

structure Recipe where
  path : List Key
  layout : Option Nat
  deriving DecidableEq, Repr

/-- A slot stores the value at the given layout. The nullary case has
no slot, represented by the unit payload in CaseValues. -/
abbrev Slots (F : Type) := Option (Nat × Value F)

def Recipe.restore (r : Recipe) (data : Slots F) : Value F :=
  enclose r.path ((data.map Prod.snd).getD (.record []))

def read (table : List Recipe) (i : Nat) (data : Slots F) : Option (Value F) := do
  let r ← table[i]?
  if r.layout = data.map Prod.fst then some (r.restore data) else none

theorem read_iff (table : List Recipe) (i : Nat) (data : Slots F) (v : Value F) :
    read table i data = some v ↔ ∃ r, table[i]? = some r ∧
      r.layout = data.map Prod.fst ∧ r.restore data = v := by
  cases h : table[i]? with
  | none => simp [read, h]
  | some r =>
    by_cases e : r.layout = data.map Prod.fst <;> simp [read, h, e]

theorem stable (table extra : List Recipe) (i : Nat) (data : Slots F) (v : Value F)
    (h : read table i data = some v) :
    read (table ++ extra) i data = some v := by
  obtain ⟨r, atIndex, layout, value⟩ := (read_iff ..).mp h
  have lt := (List.getElem?_eq_some_iff.mp atIndex).choose
  exact (read_iff ..).mpr ⟨r, by rw [List.getElem?_append_left lt, atIndex], layout, value⟩

def covered (table : List Recipe) :
    List (Nat × Slots F) → List (Value F) → Prop
  | [], [] => True
  | (i, data) :: ps, x :: xs =>
    (∃ r, table[i]? = some r ∧ r.layout = data.map Prod.fst ∧ r.restore data = x) ∧
      covered table ps xs
  | _, _ => False

/-- Before the first loop read, all the actual writes must have a
recipe. A fold can then only emit the original items in their order. -/
theorem traverse (table : List Recipe) (entries : List (Nat × Slots F))
    (items : List (Value F)) :
    entries.mapM (fun (i, data) => read table i data) = some items ↔
    covered table entries items := by
  induction entries generalizing items with
  | nil => cases items <;> simp [covered]
  | cons head tail ih =>
    obtain ⟨i, data⟩ := head
    cases h : read table i data with
    | none => cases items <;> simp [covered, ← read_iff, h]
    | some v =>
      cases items with
      | nil => simp [covered, h, Option.bind_eq_some_iff]
      | cons x xs =>
        rw [covered, ← read_iff, h, ← ih]
        simp [h, Option.bind_eq_some_iff]
        exact and_comm

namespace Replay

def check (expected actual : Recipe) : Bool := decide (expected = actual)

theorem exact (expected actual : Recipe) :
    check expected actual = true ↔
      expected.path = actual.path ∧ expected.layout = actual.layout := by
  cases expected
  cases actual
  simp [check]

theorem sound (expected actual : Recipe) (data : Slots F) (table : List Recipe) (i : Nat)
    (seen : table[i]? = some actual) (layout : expected.layout = data.map Prod.fst)
    (matched : check expected actual = true) :
    read table i data = some (expected.restore data) := by
  have same : expected = actual := of_decide_eq_true matched
  exact (read_iff ..).mpr ⟨expected, same.symm ▸ seen, layout, rfl⟩

end Replay
end Yulang.TaggedRows
