import Yulang.FieldInputs

/-!
# Structural conversions at a deferred field input (§4.3, §6.5)

The expected field types and the partial pure conversions available in
each module are supplied. An absent expectation acts by identity. At an
argument boundary we use the call site's conversions on the *record*
components. At a nominal head the declaration is kept, including the
visibility check at the read site. No rule traverses a list here.

The statements concern a finite row of first-order values. They do not
identify the expected types from source, choose a cast route, prove a
cast body total or establish that compiler ports denote those values.
-/

namespace Yulang.FieldArguments
open CaseValues

variable {F : Type}

abbrev Rules (F : Type) := Nat → Nat → Value F → Option (Value F)

/-- A source without an argument boundary cannot request a cast. -/
def component (rules : Rules F) (call : Option Nat) (key : Nat) (x : Value F) :=
  match call with
  | some site => rules site key x
  | none => some x

def fields (rules : Rules F) (call : Option Nat) :
    Bindings F → Option (Bindings F)
  | [] => some []
  | (key, x) :: xs => do
    let y ← component rules call key x
    let ys ← fields rules call xs
    return (key, y) :: ys

def enter (rules : Rules F) (call : Option Nat) : Value F → Option (Value F)
  | .record xs => Value.record <$> fields rules call xs
  | v => some v

theorem ordinary (rules : Rules F) (x : Value F) : enter rules none x = some x := by
  cases x with
  | record xs =>
    suffices fields rules none xs = some xs by simp [enter, this]
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [fields, component, ih]
  | _ => rfl

theorem nominal (rules : Rules F) (call : Option Nat) (owner tag : Nat) (x : Value F) :
    enter rules call (.nominal owner tag x) = some (.nominal owner tag x) := rfl

theorem invariant_list (rules : Rules F) (call : Option Nat) (xs : List (Value F)) :
    enter rules call (.list xs) = some (.list xs) := rfl

theorem lookup_fields (rules : Rules F) (call : Option Nat) (key : Nat)
    {xs ys : Bindings F} (ok : fields rules call xs = some ys) :
    lookup key ys = (lookup key xs).bind (component rules call key) := by
  induction xs generalizing ys with
  | nil => simp [fields] at ok; subst ys; rfl
  | cons x xs ih =>
    obtain ⟨name, x⟩ := x
    cases h : component rules call name x with
    | none => simp [fields, h] at ok
    | some y =>
      cases tail : fields rules call xs with
      | none => simp [fields, h, tail] at ok
      | some rest =>
        simp [fields, h, tail] at ok
        subst ys
        by_cases e : key = name
        · subst key; simp [lookup, h]
        · simp [lookup, e, ih tail]

theorem unchanged (rules : Rules F) (site key : Nat)
    {xs ys : Bindings F} (ok : fields rules (some site) xs = some ys)
    (extra : ∀ v, rules site key v = some v) : lookup key ys = lookup key xs := by
  rw [lookup_fields rules _ _ ok]
  cases lookup key xs <;> simp [component, extra]

def ready (rules : Rules F) (call : Option Nat) : Ty F
  | .record xs => ∀ p ∈ xs, ∃ y, component rules call p.1 p.2 = some y
  | _ => True

theorem ready_iff (rules : Rules F) (call : Option Nat) (x : Value F) :
    ready rules call x ↔ ∃ y, enter rules call x = some y := by
  cases x with
  | record xs =>
    suffices (∀ p ∈ xs, ∃ y, component rules call p.1 p.2 = some y) ↔
        ∃ ys, fields rules call xs = some ys by
      simp only [ready, enter, this]
      cases fields rules call xs <;> simp
    induction xs with
    | nil => simp [fields]
    | cons x xs ih =>
      obtain ⟨key, v⟩ := x
      simp only [List.forall_mem_cons, ih]
      cases h : component rules call key v <;> cases e : fields rules call xs <;>
        simp [fields, h, e]
  | _ => simp [ready, enter]

abbrev Use (F : Type) := FieldInputs.Step × Ty F

/-- Structural requirements pull each expected component back along
its boundary. A nominal input instead retains the read-site demand. -/
def before (rules : Rules F) (call : Option Nat) (see : FieldInputs.Visible)
    (u : Use F) : Ty F
  | .record xs => Ty.required u.1.name
      (fun v => ∃ y, component rules call u.1.name v = some y ∧ u.2 y) (.record xs)
  | v => FieldInputs.demand see u.1 u.2 v

theorem before_iff (rules : Rules F) (call : Option Nat) (see : FieldInputs.Visible)
    (u : Use F) {x y : Value F} (ok : enter rules call x = some y) :
    before rules call see u x ↔ ∃ z, FieldInputs.select see u.1 y = some z ∧ u.2 z := by
  cases x with
  | record xs =>
    cases h : fields rules call xs with
    | none => simp [enter, h] at ok
    | some ys =>
      simp [enter, h] at ok
      subst y
      simp only [before, Ty.required, FieldInputs.select, lookup_fields rules call _ h]
      cases e : lookup u.1.name xs <;> simp
  | _ => simp only [enter, Option.some.injEq] at ok; subst y
         exact FieldInputs.select_iff see _ _ _

/-- One converted argument for *all* reads, even repeated reads of
the same key. The original row remains available outside the call. -/
theorem exact (rules : Rules F) (call : Option Nat) (see : FieldInputs.Visible)
    (uses : List (Use F)) (x : Value F) :
    ready rules call x ∧ (∀ u ∈ uses, before rules call see u x) ↔
      ∃ y, enter rules call x = some y ∧
        ∀ u ∈ uses, ∃ z, FieldInputs.select see u.1 y = some z ∧ u.2 z := by
  rw [ready_iff]
  constructor
  · rintro ⟨⟨y, ok⟩, valid⟩
    exact ⟨y, ok, fun u hu => (before_iff rules call see u ok).mp (valid u hu)⟩
  · rintro ⟨y, ok, valid⟩
    exact ⟨⟨y, ok⟩, fun u hu => (before_iff rules call see u ok).mpr (valid u hu)⟩

end Yulang.FieldArguments
