import Yulang.ProductCheck

/-!
# Check-only products combining arguments and private reads

The caller supplies the *current* scalar leaves of its arguments. Distinct
coordinates can contain identical literals or refer to the same register.
Only private result coordinates are numbered anew for each use.

A summary describes a fixed tree of references. This theorem assumes the
ordinary expansion has those origins. Establishing them from source syntax
and validating the call's private code are separate obligations.
-/
namespace Yulang.UnifiedInference.MixedProduct

open Fresh (Base)
open ProductCheck

variable {α : Type} {a b n : Nat}

/-- The payload can include the exact bits of a literal. -/
abbrev Leaf (α : Type) := (Base × α) ⊕ Read
abbrev Ref (a n : Nat) := Fin a ⊕ Fin n

def Earlier (start : Nat) (input : Fin a → Leaf α) : Prop :=
  ∀ i r, input i = .inr r → r.slot < start

def resolve (input : Fin a → Leaf α) (privateCell : Fin n → Read) : Ref a n → Leaf α
  | .inl i => input i
  | .inr j => .inr (privateCell j)

/-- A nested call can forward arbitrary parent coordinates, including
repeated ones. The substitution is fixed before looking at any payload. -/
theorem compose {m : Nat} (t : Tree (Ref b m)) (args : Fin b → Ref a n)
    (place : Fin m → Fin n) (input : Fin a → Leaf α) (cell : Fin n → Read) :
    (t.map (Sum.elim args (Sum.inr ∘ place))).map (resolve input cell) =
      t.map (resolve (resolve input cell ∘ args) (cell ∘ place)) := by
  induction t with
  | read i => cases i <;> rfl
  | empty => rfl
  | cons t u ht hu => simp only [Tree.map, ht, hu]

/-- Observe every literal and external read exactly. Internal reads
reveal their tag and their sharing with other leaves. -/
structure View (α : Type) where
  atPath : Path → Option (Leaf α ⊕ Base)
  shared : Path → Path → Prop

def visible (start : Nat) : Leaf α → Leaf α ⊕ Base
  | .inl x => .inl (.inl x)
  | .inr r => if r.slot < start then .inl (.inr r) else .inr r.tag

def alias : Leaf α → Leaf α → Prop
  | .inr r, .inr s => r.slot = s.slot
  | _, _ => False

def observe (start : Nat) (t : Tree (Leaf α)) : View α where
  atPath p := (t.get p).map (visible start)
  shared p q := ∃ x y, t.get p = some x ∧ t.get q = some y ∧ alias x y

def tied (input : Fin a → Leaf α) : Ref a n → Ref a n → Prop
  | .inl i, .inl j => alias (input i) (input j)
  | .inr i, .inr j => i = j
  | _, _ => False

def view (input : Fin a → Leaf α) (tag : Fin n → Base) (t : Tree (Ref a n)) : View α where
  atPath p := (t.get p).map (Sum.map input tag)
  shared p q := ∃ x y, t.get p = some x ∧ t.get q = some y ∧ tied input x y

variable {start : Nat} {input : Fin a → Leaf α} {tag : Fin n → Base}

theorem alias_iff (before : Earlier start input) (e : Expansion tag start)
    (i j : Ref a n) :
    alias (resolve input e.cell i) (resolve input e.cell j) ↔ tied input i j := by
  cases i <;> cases j
  · rfl
  · rename_i i j
    cases h : input i with
    | inl => simp [resolve, h, alias, tied]
    | inr r =>
      have lt := Nat.lt_of_lt_of_le (before i r h) (e.privateSlot j)
      simp [resolve, h, alias, tied, Nat.ne_of_lt lt]
  · rename_i i j
    cases h : input j with
    | inl => simp [resolve, h, alias, tied]
    | inr r =>
      have lt := Nat.lt_of_lt_of_le (before j r h) (e.privateSlot i)
      simp [resolve, h, alias, tied, Nat.ne_of_gt lt]
  · exact ⟨fun h => e.distinct _ _ h, by intro h; cases h; rfl⟩

theorem exact (before : Earlier start input) (e : Expansion tag start) (t : Tree (Ref a n)) :
    observe start (t.map (resolve input e.cell)) = view input tag t := by
  have visible_eq : visible start ∘ resolve input e.cell = Sum.map input tag := by
    funext i
    cases i with
    | inl i =>
      cases h : input i with
      | inl => simp [resolve, h, visible]
      | inr r => simp [resolve, h, visible, before i r h]
    | inr j => simp [resolve, visible, Nat.not_lt.mpr (e.privateSlot j), e.typed]
  unfold observe view
  congr 1
  · funext p
    rw [project, Option.map_map, visible_eq]
  · funext p q
    rw [project, project]
    cases t.get p <;> cases t.get q <;> simp [alias_iff before e]

/-- At each call use *its own* actual arguments on both sides. Neither
the recording call nor any equality of arguments across calls is needed. -/
theorem replay {R : Type} (check : View α → R) (before : Earlier start input)
    (e : Expansion tag start) (t : Tree (Ref a n)) :
    check (observe start (t.map (resolve input e.cell))) =
      check (observe start (t.map (resolve input (fresh tag start).cell))) := by
  rw [exact before, exact before]

end Yulang.UnifiedInference.MixedProduct
