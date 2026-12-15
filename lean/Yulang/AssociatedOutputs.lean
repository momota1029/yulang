import Yulang.QualifiedExecution

/-! §6. A successful input lookup gives one dictionary for every
associated name. Project any result (including a nominal constructor)
without a second pass over the premises or a search by expected type. -/
namespace Yulang.UnifiedInference.QualifiedExecution.Outputs

open Roles (Goal Term AssocEnv RoleDecls AssocDerives assocValue)
open DictionaryParameters

/-- A lookup on a resolved goal. Failure of the head check alone does
not explain a missing dictionary, since children have their own goals. -/
def select (env : AssocEnv) (g : Goal) : Option Roles.AssocImpl :=
  match Roles.candidates env.cores g with
  | [i] => env.impls.find? (fun j => j.impl == i)
  | _ => none

theorem exact_selection (env : AssocEnv) (roles : RoleDecls)
    (wf : Roles.WellFormed env.cores) (valid : Roles.AssocWellFormed env roles)
    (g : Goal) (ok : Roles.resolve env.cores wf g = .resolved) :
    ∃ i, select env g = some i ∧ i ∈ env.impls ∧ Roles.candidates env.cores g = [i.impl] ∧
      (∀ name v, assocValue i (roles g.role) g name = some v ↔
        AssocDerives env roles g name v) ∧
      ∀ name, (∃ d, (roles g.role).assoc name = some d) →
        ∃ v, assocValue i (roles g.role) g name = some v ∧
          ∀ x, 0 < v.occurrences x → 0 < Roles.argsOccurrences x g.args := by
  obtain ⟨j, member, chosen, hit⟩ := Roles.assoc_selected_of_resolved env wf g ok
  obtain ⟨i, lookup, same, _⟩ := Roles.assoc_find member
  have mem := List.mem_of_find?_eq_some lookup
  rw [← same] at chosen hit
  refine ⟨i, by simp [select, chosen, lookup, same], mem, chosen, ?_, ?_⟩
  · intro name v
    constructor
    · intro value
      obtain ⟨k, head, children⟩ := (Roles.resolve_resolved_iff _ _ _).mp ok
      have eq : k = i.impl := List.singleton_inj.mp (head.symm.trans chosen)
      subst k
      let θ := Roles.matchingSubst i.impl.head g.args
      have sub : ∀ c ∈ i.impl.constraints, Roles.Derives env.cores (c.subst θ) :=
        fun c h => Roles.resolve_sound _ _ _ (children c h)
      unfold assocValue at value
      cases found : i.assoc.lookup name with
      | some rhs =>
        simp only [found, Option.some.injEq] at value
        subst v
        exact .explicit i θ mem hit.1 (Roles.matched_head hit) sub rhs found
      | none =>
        simp only [found, Option.map_eq_some_iff] at value
        obtain ⟨rhs, decl, rfl⟩ := value
        exact .default i θ mem hit.1 (Roles.matched_head hit) sub rhs found
          (by cases h : (roles g.role).assoc name <;> simp [h] at decl ⊢; exact decl)
    · intro derived
      rw [← Roles.assoc_independent_of_constraints env roles wf g name ok i mem chosen]
      exact Roles.assoc_derivation_agrees env roles wf valid g name ok derived
  · intro name declared
    rw [← Roles.assoc_independent_of_constraints env roles wf g name ok i mem chosen]
    exact Roles.assoc_total_closed env roles wf valid g name ok declared

theorem sound {n : Nat} {Key Atom α : Type} [DecidableEq Key]
    (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (src : Source n Key Atom) (out : Artifact δ Γ α) (σ : Assignment n Key α)
    (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (env : OperationalTyping.Env (PartialEvaluation.Result n Key Atom) (FieldInference.shapes Γ))
    (depth : Nat) (valid : ValidDecls δ) (ok : infer δ p Γ ctx src = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧
    ∀ g, Reachable δ σ src.requires g →
      ∃ i, select (scope δ σ) g = some i ∧
        assocValue i (δ.core.roles.roles g.role) g (δ.core.roles.result g.role) = some (σ.output g) ∧
        (∀ name v, assocValue i (δ.core.roles.roles g.role) g name = some v ↔
          AssocDerives (scope δ σ) δ.core.roles.roles g name v) ∧
        ∀ name, (∃ d, (δ.core.roles.roles g.role).assoc name = some d) →
          ∃ v, assocValue i (δ.core.roles.roles g.role) g name = some v ∧
            ∀ x, 0 < v.occurrences x → 0 < Roles.argsOccurrences x g.args := by
  obtain ⟨safe, all, _⟩ := QualifiedExecution.sound δ p Γ ctx src out σ c env depth valid ok typed inputs
  refine ⟨safe, ?_⟩
  intro g mem
  obtain ⟨resolved, answer, _, _⟩ := all g mem
  have ok := (RoleConstraints.resolve_exact _ (decreasing δ σ) _).mpr resolved
  obtain ⟨i, chosen, member, sel, iff, total⟩ :=
    exact_selection _ _ _ (scope_valid δ σ valid) g ok
  refine ⟨i, chosen, ?_, iff, total⟩
  rwa [← Roles.assoc_independent_of_constraints _ _ _ _ _ ok i member sel]

end Yulang.UnifiedInference.QualifiedExecution.Outputs
