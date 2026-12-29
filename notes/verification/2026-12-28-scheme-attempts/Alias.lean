import Yulang.RoleAtUse

/-! Direct evidence for the declaration used by a named projection.
    Only edges entering a join can be cut. The solver must preserve the
    head of an existing declaration and propagate a declaration over
    the uncut edge. These are premises on the successful solver. -/
namespace FieldInput
open Yulang.UnifiedInference.QualifiedExecution.RoleAtUse

abbrev Edge := Nat × Nat
def Unique (edges : List Edge) (s t : Nat) : Prop :=
  (s,t) ∈ edges ∧ ∀ i, (i,t) ∈ edges → i = s

theorem retained (edges : List Edge) (cut : Edge → Bool)
    (joins : ∀ s t, (s,t) ∈ edges → cut (s,t) = true → ∃ i, (i,t) ∈ edges ∧ i ≠ s)
    (s t : Nat) (unique : Unique edges s t) :
    Unique (edges.filter (fun e => !(cut e))) s t := by
  constructor
  · refine List.mem_filter.mpr ⟨unique.1, ?_⟩
    cases h : cut (s,t) with
    | false => rfl
    | true =>
      obtain ⟨i, hi, ne⟩ := joins s t unique.1 h
      exact (ne (unique.2 i hi)).elim
  · exact fun i hi => unique.2 i (List.mem_filter.mp hi).1

inductive Source (edges : List Edge) (decl : Nat → Option Nat) : Nat → Nat → Prop
| here (i d : Nat) (fixed : decl i = some d) : Source edges decl i d
| step (s t d : Nat) (earlier : Source edges decl s d) (one : Unique edges s t) :
    Source edges decl t d

theorem kept (edges : List Edge) (decl after : Nat → Option Nat)
    (fixed : ∀ i d, decl i = some d → after i = some d)
    (sends : ∀ s t d, Unique edges s t → after s = some d → after t = some d)
    (i d : Nat) (source : Source edges decl i d) : after i = some d := by
  induction source with
  | here i d eq => exact fixed i d eq
  | step s t d _ one ih => exact sends s t d one ih

theorem all_fields {Field : Type} (edges : List Edge) (known hint after : Nat → Option Nat)
    (lookup : Nat → Nat → Option Field)
    (fixed : ∀ i d, known i = some d → after i = some d)
    (sends : ∀ s t d, Unique edges s t → after s = some d → after t = some d)
    (valid : ∀ i d, hint i = some d → Source edges known i d)
    (sites : List Nat) (fields : List Field)
    (ready : sites.mapM (fun s => (hint s).bind (lookup s)) = some fields) :
    sites.mapM (fun s => (after s).bind (lookup s)) = some fields :=
  declared_fields hint after lookup (fun i d h =>
    kept edges known after fixed sends i d (valid i d h)) sites fields ready

#print axioms retained
#print axioms kept
#print axioms all_fields
end FieldInput
