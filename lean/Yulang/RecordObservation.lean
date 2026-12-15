import Yulang.RecordUpdate
import Yulang.SignedHandler

/-! Structural display observes a completed product. Named writes select a
visible slot of the original owner and reuse its representation. -/
namespace Yulang.UnifiedInference.RecordObservation

open Directed OperationalTyping InfiniteOperationalCorrespondence
open RecursiveEffects (SchemeEnv)
open InfiniteRowHygiene (BoundedBy)
open FieldInference (Layout Slot slot shapes Artifact Program)

variable {n : Nat} {Key Atom α : Type} {s : Shape}

/-- Components have already been rendered in argument position. -/
def display (parts : List (String × String)) : String :=
  let ordered := parts.mergeSort (fun x y => decide (x.1 ≤ y.1))
  "{" ++ String.intercalate ", " (ordered.map fun (k,v) => k ++ ": " ++ v) ++ "}"

#guard display [("z", reprStr "two words"), ("a", display [("x", "1")])] =
    "{a: {x: 1}, z: \"two words\"}"

def observe (parts : Value n Key Atom s → List (String × String))
    (tree : Tree n Key Atom s) : Computation n Key Atom Atom String :=
  tree.bind fun v => .pure (display (parts v))

theorem observe_bound (parts : Value n Key Atom s → List (String × String))
    (tree : Tree n Key Atom s) (c : CoreComp n Key)
    (safe : ∀ depth, SafePrefix c depth tree) :
    BoundedBy c.2 (observe parts tree) := by
  induction tree with
  | pure => trivial
  | request mark arg k ih =>
      exact ⟨(safe 1).1, fun v => ih v (fun d => (safe (d+1)).2 v)⟩

theorem display_sound [DecidableEq Key]
    (δ : CompanionInference.Decls n Key Atom) (Γ : List Layout)
    (ctx : SchemeEnv Key (Fin n) α) (src : Program n Key Atom)
    (out : Artifact n Key Atom Γ α) (ρ : α → CoreComp n Key) (c : CoreComp n Key)
    (env : Env (Tree n Key Atom) (shapes Γ))
    (parts : Value n Key Atom out.layout.shape → List (String × String))
    (valid : CompanionInference.ValidDecls δ)
    (ok : CompanionInference.infer δ src Γ ctx = some out)
    (typed : Instance out.scheme ρ c) (inputs : EnvRel ctx ρ env) :
    BoundedBy c.2 (observe parts (SignedHandler.run env out.code)) :=
  observe_bound _ _ c fun depth =>
    SignedHandler.companion_sound δ Γ ctx src out ρ c env depth valid ok typed inputs

variable {owner key : Nat} {fields result : Layout} {names : List Nat}

def select (δ : FieldInference.Decls n Key Atom) (visible : Nat → Bool)
    (owner key : Nat) (names : List Nat) (fields : Layout) :
    Option (Σ l, Slot names fields key l) :=
  if visible owner && δ.fields owner == some names then slot key names fields else none

theorem select_exact (δ : FieldInference.Decls n Key Atom) (visible : Nat → Bool)
    (fits : FieldInference.Fits names fields) :
    (select δ visible owner key names fields).isSome = true ↔
      visible owner = true ∧ δ.fields owner = some names ∧ key ∈ names := by
  simp only [select, Bool.and_eq_true, beq_iff_eq]
  split <;> simp_all [FieldInference.slot_found key names fields fits]

def replace (p : Slot names fields key result)
    (v : Value n Key Atom (Layout.record owner fields).shape)
    (x : Value n Key Atom result.shape) :
    Value n Key Atom (Layout.record owner fields).shape := p.replace v x

theorem preserve (p : Slot names fields key result) (v : Value n Key Atom fields.shape)
    (x : Value n Key Atom result.shape) :
    p.read (replace (owner := owner) p v x) = x ∧
    ∀ {other : Nat} {l : Layout} (q : Slot names fields other l), key ≠ other →
      q.read (replace (owner := owner) p v x) = q.read v :=
  ⟨p.read_replace v x, fun q diff => p.read_other q diff v x⟩

theorem update_sound [DecidableEq Key] {Γ : List Shape}
    (p : Slot names fields key result) (ctx : SchemeEnv Key (Fin n) α)
    (src : Expr n Key Atom Γ (Layout.record owner fields).shape)
    (rhs : Expr n Key Atom Γ result.shape)
    (ρ : α → CoreComp n Key) (c : CoreComp n Key) (env : Env (Tree n Key Atom) Γ) (depth : Nat)
    (ok : Instance (infer ctx (.last (p.update src rhs))) ρ c)
    (inputs : EnvRel ctx ρ env) :
    SafePrefix c depth ((SignedHandler.run env rhs).bind fun w =>
      (SignedHandler.run env src).bind fun v => .pure (replace (owner := owner) p v w)) := by
  simp only [SignedHandler.run_eq_eval]
  exact p.update_sound ctx src rhs ρ c env depth ok inputs

end Yulang.UnifiedInference.RecordObservation
