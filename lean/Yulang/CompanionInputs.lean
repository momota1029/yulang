import Yulang.FieldInputs

/-!
# Late selection of standard methods (§4.3, §6.4)

An inferred read may be instantiated with a record on one call and a
standard receiver on another. The delayed read has already been assigned
an empty immediate effect row. Only the first application, to the receiver,
has to be pure. A returned callable, including its own row, is an opaque
answer in A. A client predicate can impose further demands on that answer.

The caller supplies the lexical table and the resolved receiver class.
This model uses FieldInputs' first-order record and nominal values. Other
standard receivers use the remaining representations. It does not derive
schemes, execute a body, select user methods or solve latent effect rows.
-/
namespace Yulang.CompanionInputs
open CaseValues FieldInputs

structure Offer (A : Type) where
  immediate : List Nat
  answer : A

abbrev Table (F A : Type) := Nat → Nat → Value F → Option (Offer A)
abbrev Answer (F A : Type) := Sum (Value F) A
abbrev Test (F A : Type) := Answer F A → Prop

def candidate (see : Visible) (s : Step) (v : Value F) : Bool :=
  s.mode == .read && FieldInputs.Replay.receiver see s v == .other

def resolve (see : Visible) (table : Table F A) (s : Step) (v : Value F) :
    Option (Answer F A) :=
  if candidate see s v then
    match table s.site s.name v with
    | some ⟨[], y⟩ => some (.inr y)
    | _ => none
  else
    (FieldInputs.select see s v).map Sum.inl

def accepts (see : Visible) (table : Table F A) (s : Step) (test : Test F A) : Ty F :=
  fun v =>
    demand see s (fun y => test (.inl y)) v ∨
    (candidate see s v = true ∧
      ∃ y, table s.site s.name v = some ⟨[], y⟩ ∧ test (.inr y))

theorem no_field (see : Visible) (s : Step) (v : Value F)
    (eligible : candidate see s v = true) : FieldInputs.select see s v = none := by
  cases v with
  | nominal _ _ val =>
    cases val <;> simp [candidate, FieldInputs.Replay.receiver, FieldInputs.select] at *
  | _ => simp [candidate, FieldInputs.Replay.receiver, FieldInputs.select] at *

theorem exact_iff (see : Visible) (table : Table F A) (s : Step) (test : Test F A) (v : Value F) :
    accepts see table s test v ↔ ∃ y, resolve see table s v = some y ∧ test y := by
  unfold accepts
  rw [FieldInputs.select_iff]
  cases c : candidate see s v with
  | false =>
    cases h : FieldInputs.select see s v <;> simp [resolve, c, h]
  | true =>
    rw [no_field see s v c]
    cases h : table s.site s.name v with
    | none => simp [resolve, c, h]
    | some o =>
      obtain ⟨row, a⟩ := o
      cases row <;> simp [resolve, c, h]

theorem annotated (see : Visible) (table : Table F A) (site name : Nat) (test : Test F A) :
    accepts see table ⟨site, name, .record⟩ test =
      Ty.required name (fun y => test (.inl y)) := by
  funext v
  simp only [accepts, FieldInputs.record_only]
  simp [candidate]

theorem immediate (see : Visible) (table : Table F A) (s : Step) (test : Test F A)
    (v : Value F) (c : candidate see s v = true) (op : Nat) (ops : List Nat) (a : A)
    (effect : table s.site s.name v = some ⟨op :: ops, a⟩) :
    ¬accepts see table s test v := by
  simp [exact_iff, resolve, c, effect]

/-- All the uses of a path remain obligations. A working receiver
does not discharge any other call, even if that call is never run. -/
theorem interval_iff (see : Visible) (table : Table F A) (s : Step)
    (lower upper : Ty F) (tests : List (Test F A)) :
    (∃ t : Ty F, Ty.Le lower t ∧ Ty.Le t upper ∧
      ∀ test ∈ tests, Ty.Le t (accepts see table s test)) ↔
    ∀ v, lower v → upper v ∧
      ∀ test ∈ tests, ∃ a, resolve see table s v = some a ∧ test a := by
  constructor
  · rintro ⟨t, lo, hi, used⟩ v hv
    exact ⟨hi _ (lo v hv), fun test mem => (exact_iff ..).mp (used test mem _ (lo v hv))⟩
  · intro h
    exact ⟨lower, fun _ hv => hv, fun v hv => (h v hv).1,
      fun test mem v hv => (exact_iff ..).mpr ((h v hv).2 test mem)⟩

/-- Empty records have no named fields and cannot select a companion.
This witness is independent of the declaration table and visibility. -/
theorem empty_record (see : Visible) (table : Table F A) (s : Step) :
    resolve see table s (.record []) = none := by
  simp [resolve, candidate, FieldInputs.Replay.receiver, FieldInputs.select, lookup]

/-- An admitted empty record refutes every nonempty collection of
field demands. An unused value must still fit its explicit upper bound. -/
theorem with_empty_iff (see : Visible) (table : Table F A) (s : Step)
    (lower upper : Ty F) (tests : List (Test F A)) (missing : lower (.record [])) :
    (∃ t : Ty F, Ty.Le lower t ∧ Ty.Le t upper ∧
      ∀ test ∈ tests, Ty.Le t (accepts see table s test)) ↔
    Ty.Le lower upper ∧ tests = [] := by
  rw [interval_iff]
  constructor
  · intro h
    refine ⟨fun v hv => (h v hv).1, ?_⟩
    cases tests with
    | nil => rfl
    | cons test rest =>
      obtain ⟨a, found, _⟩ := (h _ missing).2 test (by simp)
      rw [empty_record] at found
      contradiction
  · rintro ⟨fits, rfl⟩ v hv
    exact ⟨fits v hv, by simp⟩

/-- §4.1. The concrete value hidden by any cannot license a selection. -/
theorem any_iff (see : Visible) (table : Table F A) (s : Step)
    (upper : Ty F) (tests : List (Test F A)) :
    (∃ t : Ty F, Ty.Le Ty.any t ∧ Ty.Le t upper ∧
      ∀ test ∈ tests, Ty.Le t (accepts see table s test)) ↔
    Ty.Le Ty.any upper ∧ tests = [] :=
  with_empty_iff see table s Ty.any upper tests True.intro

namespace Replay

def check (mode : Mode) (standard found pureReceiver : Bool) : Bool :=
  mode == .read && standard && found && pureReceiver

theorem check_iff (see : Visible) (table : Table F A) (s : Step) (v : Value F) :
    let entry := table s.site s.name v
    check s.mode (FieldInputs.Replay.receiver see s v == .other) entry.isSome
      (entry.any fun x => x.immediate.isEmpty) = true ↔
      ∃ y, resolve see table s v = some (.inr y) := by
  dsimp only
  unfold check
  change (candidate see s v && _ && _) = true ↔ _
  cases c : candidate see s v with
  | false => simp [resolve, c, Option.map_eq_some_iff]
  | true =>
    cases h : table s.site s.name v with
    | none => simp [resolve, c, h]
    | some o =>
      obtain ⟨row, a⟩ := o
      cases row <;> simp [resolve, c, h]

end Replay
end Yulang.CompanionInputs
