import Yulang.AssociatedOutputs

/-! §6.3. A unary or binary role may return a named output of a unary
prerequisite on its receiver. Check every installed ground signature,
including unused ones, against the type-only declarations in scope.
Value arguments never enter the key of a unary role. -/
namespace Yulang.UnifiedInference.QualifiedExecution.ReceiverOutputs

open DictionaryParameters
open Roles (Goal Term AssocEnv RoleDecls AssocImpl assocValue AssocDerives)

structure Projection where
  parent : Nat
  field : Nat

structure Registry where
  types : AssocEnv
  decreasing : Roles.WellFormed types.cores
  projection : Nat → Option Projection

variable {n : Nat} {Key Atom α : Type} (r : Registry) (δ : Decls n Key Atom)

def lookup (p : Projection) (receiver : Term) : Option Term :=
  Roles.assocOf r.types δ.core.roles.roles r.decreasing ⟨p.parent, [receiver]⟩ p.field

theorem lookup_exact (valid : Roles.AssocWellFormed r.types δ.core.roles.roles)
    (p : Projection) (receiver value : Term) :
    lookup r δ p receiver = some value ↔
      let g : Goal := ⟨p.parent, [receiver]⟩
      Roles.resolve r.types.cores r.decreasing g = .resolved ∧
        AssocDerives r.types δ.core.roles.roles g p.field value := by
  let g : Goal := ⟨p.parent, [receiver]⟩
  by_cases ok : Roles.resolve r.types.cores r.decreasing g = .resolved
  · obtain ⟨i, _, mem, sel, eq, _⟩ :=
      Outputs.exact_selection _ _ _ valid g ok
    unfold lookup
    rw [Roles.assoc_independent_of_constraints _ _ _ g _ ok i mem sel, eq]
    exact (and_iff_right ok).symm
  · simp [lookup, Roles.assocOf, show Roles.resolve r.types.cores r.decreasing
      ⟨p.parent, [receiver]⟩ ≠ .resolved from ok]

def check (i : AssocImpl) : Bool :=
  match r.projection i.impl.role with
  | none => true
  | some p =>
    match i.impl.head with
    | .app f [] :: tail =>
      (match tail with
       | [] | [.app _ []] => true
       | _ => false) &&
      match lookup r δ p (.app f []) with
      | none => false
      | some v => decide (assocValue i (δ.core.roles.roles i.impl.role)
          ⟨i.impl.role, .app f [] :: tail⟩ (δ.core.roles.result i.impl.role) = some v)
    | _ => false

private theorem checked (i : AssocImpl) (g : Goal) (p : Projection) (v : Term)
    (ok : check r δ i = true) (hit : Roles.Matches i.impl g)
    (proj : r.projection g.role = some p)
    (output : assocValue i (δ.core.roles.roles g.role) g (δ.core.roles.result g.role) = some v) :
    ∃ f tail, g.args = .app f [] :: tail ∧
      (tail = [] ∨ ∃ x, tail = [.app x []]) ∧ lookup r δ p (.app f []) = some v := by
  obtain ⟨same, θ, matchesHead⟩ := hit
  unfold check at ok
  rw [same, proj] at ok
  simp only at ok
  split at ok
  · rename_i f x head
    obtain ⟨shape, ok⟩ := Bool.and_eq_true_iff.mp ok
    have ground : x = [] ∨ ∃ a, x = [.app a []] := by
      split at shape <;> simp_all
    rw [head] at matchesHead
    have sameArgs : g.args = .app f [] :: x := by
      rcases ground with rfl | ⟨a, rfl⟩ <;>
        simpa [Roles.substArgs, Roles.Term.subst] using matchesHead.symm
    refine ⟨f, x, sameArgs, ground, ?_⟩
    split at ok
    · contradiction
    · rename_i a h
      have result := of_decide_eq_true ok
      rw [← sameArgs] at result
      exact h.trans (result.symm.trans output)
  · contradiction

variable [DecidableEq Key] (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (src : Source n Key Atom)

def infer : Option (Artifact δ Γ α) :=
  if δ.library.impls.all (check r δ) then QualifiedExecution.infer δ p Γ ctx src else none

theorem sound (out : Artifact δ Γ α) (σ : Assignment n Key α)
    (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (env : OperationalTyping.Env (PartialEvaluation.Result n Key Atom) (FieldInference.shapes Γ))
    (depth : Nat) (valid : ValidDecls δ) (ok : infer r δ p Γ ctx src = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧
    (∀ i ∈ δ.library.impls, check r δ i = true) ∧
    ∀ g, Reachable δ σ src.requires g → ∀ a, r.projection g.role = some a →
      ∃ f tail, g.args = .app f [] :: tail ∧ (tail = [] ∨ ∃ x, tail = [.app x []]) ∧
        lookup r δ a (.app f []) = some (σ.output g) := by
  unfold infer at ok
  split at ok
  · rename_i all
    have installed := List.all_eq_true.mp all
    obtain ⟨safe, _⟩ := QualifiedExecution.sound δ p Γ ctx src out σ c env depth valid ok typed inputs
    refine ⟨safe, installed, ?_⟩
    intro g reachable a proj
    have same : (scheme δ Γ out).requires = src.requires := by
      unfold QualifiedExecution.infer QualifiedExecution.inferUsing at ok
      obtain ⟨_, _, next⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp next
      cases Option.some.inj eq
      rfl
    obtain ⟨i, mem, hit, _, result, _⟩ := typed.1 g (same.symm ▸ reachable)
    exact checked r δ i g a _ (installed _ (List.mem_filter.mp mem).1) hit proj result
  · contradiction

end Yulang.UnifiedInference.QualifiedExecution.ReceiverOutputs
