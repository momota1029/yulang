import Yulang.OptionInputs

/-!
# Storing nominal values under optional layers (§4.1, §4b.1, §6.5)

Keep the constructors of stored user values. An optional representation
with a vacant child can still serve a deeper demand without fabricating a
scalar or a nominal tag. Its length columns record every enclosing just.

This uses the first-order values of CaseValues. The prelude tags, target
type and source layout are resolved in advance. Detecting an empty writer
in a compiled program and identifying its declared owner are separate.
-/
namespace Yulang.OptionalRows
open CaseValues OptionInputs

variable {F : Type}

def fits (a : Ty F) (xs : List (Value F)) : Prop := ∀ x ∈ xs, a x

/-- Reject malformed tags. Nil at any level contributes no payload. -/
def item : Nat → Value F → Option (List (Value F))
  | 0, x => some [x]
  | _+1, .variant 0 (.record []) => some []
  | n+1, .variant 1 y => item n y
  | _+1, _ => none

def rows (n : Nat) : List (Value F) → Option (List (Value F))
  | [] => some []
  | x :: xs => do
    let ys ← item n x
    let zs ← rows n xs
    return ys ++ zs

theorem item_iff (n : Nat) (a : Ty F) (x : Value F) :
    (∃ ys, item n x = some ys ∧ fits a ys) ↔ nest n a x := by
  induction n generalizing x with
  | zero => simp [item, fits, nest]
  | succ n ih =>
    constructor
    · rintro ⟨ys, eq, ok⟩
      cases x <;> try contradiction
      rename_i tag y
      cases tag with
      | zero =>
        cases y <;> try contradiction
        rename_i fields
        cases fields <;> try contradiction
        exact .inl rfl
      | succ k =>
        cases k <;> try contradiction
        exact .inr ⟨y, rfl, (ih y).mp ⟨ys, eq, ok⟩⟩
    · rintro (rfl | ⟨y, rfl, h⟩)
      · exact ⟨[], rfl, by simp [fits]⟩
      · exact (ih y).mpr h

theorem append (n : Nat) (xs ys : List (Value F)) :
    rows n (xs ++ ys) = (do
      let a ← rows n xs
      let b ← rows n ys
      return a ++ b) := by
  induction xs with
  | nil => cases h : rows n ys <;> simp [rows, h]
  | cons x xs ih =>
    cases h : item n x <;> cases p : rows n xs <;> cases q : rows n ys <;>
      simp [rows, ih, h, p, q]

theorem rows_iff (n : Nat) (a : Ty F) (xs : List (Value F)) :
    (∃ ys, rows n xs = some ys ∧ fits a ys) ↔ fits (nest n a) xs := by
  induction xs with
  | nil => simp [rows, fits]
  | cons x xs ih =>
    have eq : fits (nest n a) (x :: xs) ↔ nest n a x ∧ fits (nest n a) xs := by
      simp [fits]
    rw [eq, ← item_iff, ← ih]
    cases h : item n x <;> cases k : rows n xs <;> simp [rows, fits, h, k, or_imp, forall_and]

theorem vacant (n : Nat) (xs : List (Value F)) :
    rows n xs = some [] ↔ fits (nest n Ty.never) xs := by
  rw [← rows_iff]
  constructor
  · exact fun h => ⟨[], h, by simp [fits]⟩
  · rintro ⟨_ | ⟨y, ys⟩, h, ok⟩
    · exact h
    · exact False.elim (ok y (by simp))

theorem all_types (n : Nat) (xs : List (Value F)) :
    rows n xs = some [] ↔ ∀ a : Ty F, fits (nest n a) xs := by
  constructor
  · exact fun h a => (rows_iff n a xs).mp ⟨[], h, by simp [fits]⟩
  · exact fun h => (vacant n xs).mpr (h Ty.never)

theorem extend (n m : Nat) (a : Ty F) (xs : List (Value F))
    (empty : rows n xs = some []) : fits (nest (n + m) a) xs := by
  rw [OptionInputs.add]
  exact (all_types n xs).mp empty _

theorem same_owner (n owner : Nat) (decl : Variants.Merged.Row Nat (Ty F))
    (xs ys : List (Value F)) (found : rows n xs = some ys) :
    fits (nest n (Ty.nominals owner decl)) xs ↔
      ∀ y ∈ ys, ∃ tag data payload, y = .nominal owner tag data ∧
        Variants.Merged.lookup tag decl = some payload ∧ payload data := by
  rw [← rows_iff, found]
  simp only [Option.some.injEq, exists_eq_left']
  apply forall_congr'
  intro y
  apply forall_congr'
  intro _
  cases y <;> simp [Ty.nominals]
  constructor
  · rintro ⟨h, valid⟩
    exact ⟨_, _, ⟨h, rfl, rfl⟩, valid⟩
  · rintro ⟨_, _, ⟨h, rfl, rfl⟩, valid⟩
    exact ⟨h, valid⟩

/-- Once the location has a declared element type, a replacement is
checked at that type. A fresh view of the same location has exactly
the same admissible writes. The index denotes an existing position. -/
theorem update_iff (a : Ty F) (before after : List (Value F)) (old x : Value F)
    (ready : fits a (before ++ old :: after)) :
    (∃ b : Ty F, Ty.Le a b ∧ Ty.Le b a ∧ b x) ↔ fits a (before ++ x :: after) := by
  constructor
  · rintro ⟨b, _, back, incoming⟩ y hy
    rcases List.mem_append.mp hy with h | h
    · exact ready y (List.mem_append_left _ h)
    rcases List.mem_cons.mp h with rfl | h
    · exact back _ incoming
    · exact ready y (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  · intro updated
    exact ⟨a, fun _ h => h, fun _ h => h, updated x (by simp)⟩

/-- A constructor with identical payload and tag from a different
declaration cannot be stored, even below several layers of just. -/
theorem write_iff (n owner actual tag : Nat) (decl : Variants.Merged.Row Nat (Ty F))
    (before after : List (Value F)) (old data : Value F)
    (ready : fits (nest n (Ty.nominals owner decl)) (before ++ old :: after)) :
    fits (nest n (Ty.nominals owner decl))
        (before ++ wrap n (.nominal actual tag data) :: after) ↔
      actual = owner ∧ ∃ payload, Variants.Merged.lookup tag decl = some payload ∧
        payload data := by
  have h : nest n (Ty.nominals owner decl) (wrap n (.nominal actual tag data)) ↔
      Ty.nominals owner decl (.nominal actual tag data) := by
    simpa [nest] using peel 0 n (Ty.nominals owner decl) (.nominal actual tag data)
  rw [← update_iff _ _ _ _ _ ready]
  exact ⟨fun ⟨_, _, back, ok⟩ => h.mp (back _ ok),
    fun ok => ⟨_, fun _ ha => ha, fun _ ha => ha, h.mpr ok⟩⟩

namespace Replay

def check (observed demanded : Nat) (clear : Bool) : Bool :=
  decide (observed ≤ demanded) && clear

theorem exact (observed demanded : Nat) (xs : List (Value F)) (clear : Bool)
    (fact : clear = true ↔ rows observed xs = some []) :
    check observed demanded clear = true ↔
      observed ≤ demanded ∧ ∀ a : Ty F, fits (nest observed a) xs := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, fact, all_types]

theorem sound (observed demanded : Nat) (xs : List (Value F)) (clear : Bool)
    (fact : clear = true → rows observed xs = some [])
    (ok : check observed demanded clear = true) (a : Ty F) :
    fits (nest demanded a) xs := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  simpa [Nat.add_sub_of_le ok.1] using
    extend observed (demanded - observed) a xs (fact ok.2)

end Replay
end Yulang.OptionalRows
