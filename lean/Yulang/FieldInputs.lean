import Yulang.CaseValues

/-!
# Deferring a named field read to each use (§4.3, §6.4)

An unannotated read and an explicit anonymous record requirement differ
at a nominal receiver. A nominal value represents a named struct here
only when its constructor carries a record and the site can inspect the
named field. Visibility is supplied at the original read site.

The carrier is first order. Receiver identity, the declaration table,
lexical scope and each field's type argument substitution are inputs.
There is no choice of a role, method, cast or write in this model.
-/
namespace Yulang.FieldInputs
open CaseValues

inductive Mode where
  | read
  | record
  deriving DecidableEq, Repr

structure Step where
  site : Nat
  name : Nat
  mode : Mode

abbrev Visible := Nat → Nat → Nat → Nat → Bool

def allows (mode : Mode) (visible : Bool) : Bool :=
  mode == .read && visible

def select (see : Visible) (s : Step) : Value F → Option (Value F)
  | .record fields => lookup s.name fields
  | .nominal owner ctor (.record fields) =>
      if allows s.mode (see s.site owner ctor s.name) then lookup s.name fields else none
  | _ => none

/-- A structural field type stays structural. Only a read with a
visible declaration has the second interpretation. -/
def demand (see : Visible) (s : Step) (result : Ty F) : Ty F :=
  fun v => Ty.required s.name result v ∨
    ∃ owner ctor, s.mode = .read ∧ see s.site owner ctor s.name = true ∧
      Ty.nominal owner ctor (Ty.required s.name result) v

theorem select_iff (see : Visible) (s : Step) (result : Ty F) (v : Value F) :
    demand see s result v ↔ ∃ y, select see s v = some y ∧ result y := by
  cases v with
  | nominal owner ctor val =>
    cases val <;> simp [demand, Ty.nominal, Ty.required, select, allows, and_assoc]
    grind
  | _ => simp [demand, Ty.nominal, Ty.required, select]

theorem record_only (see : Visible) (site name : Nat) (result : Ty F) :
    demand see ⟨site, name, .record⟩ result = Ty.required name result := by
  funext v
  simp [demand]

theorem hidden (see : Visible) (s : Step) (owner ctor : Nat) (val : Value F)
    (inaccessible : see s.site owner ctor s.name = false) :
    select see s (.nominal owner ctor val) = none := by
  cases val <;> simp [select, allows, inaccessible]

theorem same_payload (see : Visible) (site name owner ctor : Nat)
    (fields : Bindings F) (visible : see site owner ctor name = true) :
    select see ⟨site, name, .read⟩ (.nominal owner ctor (.record fields)) =
    select see ⟨site, name, .read⟩ (.record fields) := by
  simp [select, allows, visible]

def project (see : Visible) (path : List Step) (v : Value F) : Option (Value F) :=
  path.foldlM (fun x s => select see s x) v

def required (see : Visible) (path : List Step) (result : Ty F) : Ty F :=
  path.foldr (demand see) result

theorem project_iff (see : Visible) (path : List Step) (result : Ty F) (v : Value F) :
    required see path result v ↔ ∃ y, project see path v = some y ∧ result y := by
  induction path generalizing v with
  | nil => simp [required, project]
  | cons s path ih =>
    change demand see s (required see path result) v ↔ _
    rw [select_iff]
    change _ ↔ ∃ y, (select see s v).bind (project see path) = some y ∧ result y
    cases select see s v <;> simp [ih]

/-- The weakest requirement on all actual arguments, with no promise
that different calls share a nominal identity. -/
theorem least (see : Visible) (path : List Step) (inputs result : Ty F) :
    Ty.Le inputs (required see path result) ↔
      ∀ v, inputs v → ∃ y, project see path v = some y ∧ result y := by
  simp only [Ty.Le, project_iff]

def matchesResults : List (Value F × Ty F) → List (Value F) → Prop
  | [], [] => True
  | p :: ps, y :: ys => p.2 y ∧ matchesResults ps ys
  | _, _ => False

/-- Different uses of the same path may constrain different outputs. -/
theorem instantiate (see : Visible) (path : List Step) (uses : List (Value F × Ty F)) :
    (∀ p ∈ uses, required see path p.2 p.1) ↔
    ∃ results, uses.mapM (fun p => project see path p.1) = some results ∧
      matchesResults uses results := by
  induction uses with
  | nil => simp [matchesResults]
  | cons p uses ih =>
    simp only [List.forall_mem_cons, project_iff see path p.2 p.1, ih, List.mapM_cons]
    constructor
    · rintro ⟨⟨y, first, valid⟩, rest, next, tail⟩
      exact ⟨y :: rest, by simp [first, next], ⟨valid, tail⟩⟩
    · rintro ⟨results, eq, ok⟩
      cases first : project see path p.1 with
      | none => simp [first] at eq
      | some y =>
        cases next : uses.mapM (fun p => project see path p.1) with
        | none => simp [first, next] at eq
        | some ys =>
          simp [first, next] at eq
          subst results
          exact ⟨⟨y, rfl, ok.1⟩, ys, rfl, ok.2⟩

namespace Replay

inductive Receiver where
  | record
  | nominal (owner : Nat) (visible : Bool)
  | other
  deriving DecidableEq, Repr

def receiver (see : Visible) (s : Step) : Value F → Receiver
  | .record _ => .record
  | .nominal owner ctor (.record _) => .nominal owner (see s.site owner ctor s.name)
  | _ => .other

def contains (name : Nat) : Value F → Bool
  | .record fields | .nominal _ _ (.record fields) => (lookup name fields).isSome
  | _ => false

def check (mode : Mode) (found : Bool) : Receiver → Bool
  | .record => found
  | .nominal _ visible => allows mode visible && found
  | .other => false

theorem check_iff (see : Visible) (s : Step) (v : Value F) :
    check s.mode (contains s.name v) (receiver see s v) = true ↔ demand see s Ty.any v := by
  rw [select_iff]
  cases v with
  | nominal _ _ val =>
    cases val <;> simp [contains, receiver, check, select, Ty.any, Option.isSome_iff_exists]
  | _ => simp [contains, receiver, check, select, Ty.any, Option.isSome_iff_exists]

end Replay
end Yulang.FieldInputs
