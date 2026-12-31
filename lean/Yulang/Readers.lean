import Std

/-!
# Subscriptions to unshaped classes

An event combines representatives a and b into a. If the class gains a
constructor all its readers leave the index. Other readers keep waiting.
Each reader has a source ordinal, independent of the order of union.
-/
namespace Yulang.UnifiedInference.Readers

abbrev Index := Nat → Nat → Prop

structure Merge where
  left : Nat
  right : Nat
  known : Bool

abbrev Merge.touches (m : Merge) (c : Nat) := c = m.left ∨ c = m.right

def Merge.send (m : Merge) (c : Nat) : Option Nat :=
  if m.touches c then if m.known then none else some m.left else some c

def Merge.update (m : Merge) (w : Index) : Index :=
  fun c i =>
    (¬m.touches c ∧ w c i) ∨
    (m.known = false ∧ c = m.left ∧ (w m.left i ∨ w m.right i))

def Merge.wake (m : Merge) (w : Index) (i : Nat) :=
  m.known = true ∧ (w m.left i ∨ w m.right i)

def Exact (w : Index) (owner : Nat → Option Nat) :=
  ∀ c i, w c i ↔ owner i = some c

variable {w : Index} {owner : Nat → Option Nat}

/-- Constant-many bucket operations implement the pointwise change of
all subscriptions, including a merge of two nonempty waiting lists. -/
theorem update (m : Merge) (h : Exact w owner) :
    Exact (m.update w) (fun i => (owner i).bind m.send) := by
  unfold Exact at h
  intro c i
  simp only [Merge.update, h, Merge.touches]
  cases e : owner i with
  | none => simp
  | some x =>
    simp only [Option.bind_some, Merge.send, Merge.touches, Option.some.injEq]
    split
    · cases m.known <;> simp_all <;> grind
    · grind

theorem wake (m : Merge) (h : Exact w owner) (i : Nat) :
    m.wake w i ↔ (owner i).isSome ∧ (owner i).bind m.send = none := by
  unfold Exact at h
  simp only [Merge.wake, h]
  cases owner i with
  | none => simp
  | some x =>
    cases e : m.known <;> simp [Merge.send, Merge.touches, e] <;> grind

def finish (i : Nat) : List Merge → Index → Prop
  | [], _ => False
  | m :: ms, w => m.wake w i ∨ finish i ms (m.update w)

def after (c : Option Nat) (ms : List Merge) :=
  ms.foldl (fun o m => o.bind m.send) c

theorem after_none (ms : List Merge) : after none ms = none := by
  induction ms with
  | nil => rfl
  | cons m ms ih => exact ih

theorem exact_waves (ms : List Merge) (h : Exact w owner) (i : Nat) :
    finish i ms w ↔ (owner i).isSome ∧ after (owner i) ms = none := by
  induction ms generalizing w owner with
  | nil => cases owner i <;> simp [finish, after]
  | cons m ms ih =>
    rw [finish, wake m h, ih (update m h)]
    change ((_ ∧ _) ∨ (_ ∧ after _ ms = none)) ↔
      (owner i).isSome ∧ after ((owner i).bind m.send) ms = none
    cases e : owner i with
    | none => simp
    | some x =>
      cases (some x).bind m.send <;> simp [after_none]

end Yulang.UnifiedInference.Readers
