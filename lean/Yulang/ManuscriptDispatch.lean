import Yulang.Manuscript

/-! Exhaustive dispatch on script arguments. Static checking visits every
arm, including shadowed arms. A run picks the first matching arm. -/
namespace Yulang.UnifiedInference.QualifiedExecution.Manuscript
open InlineTree DictionaryParameters
open RecursiveRows (algebra)
open Roles (Term)

inductive Dispatch where
  | otherwise (actions : List Action)
  | arm (matchesArgs : List String → Bool) (actions : List Action) (rest : Dispatch)

namespace Dispatch

def requirements : Dispatch → List Action
  | .otherwise body => body
  | .arm _ body rest => body ++ requirements rest

def select (args : List String) : Dispatch → List Action
  | .otherwise body => body
  | .arm accepts body rest => if accepts args then body else select args rest

variable {n : Nat} {Key Atom α : Type} (doc : Tree (Item n Key α))

theorem arm_exact (accepts : List String → Bool) (body : List Action) (rest : Dispatch)
    (f : Term) (x : Item n Key α) :
    (f, x) ∈ trace doc (requirements (.arm accepts body rest)) ↔
    (f, x) ∈ trace doc body ∨ (f, x) ∈ trace doc rest.requirements := by
  simp [occurs, requirements, or_and_right]

theorem selected (d : Dispatch) (args : List String) :
    ∀ a ∈ d.select args, a ∈ d.requirements := by
  induction d with
  | otherwise => simp [select, requirements]
  | arm accepts body rest ih =>
    intro a mem
    simp only [select] at mem
    rw [requirements, List.mem_append]
    split at mem
    · exact .inl mem
    · exact .inr (ih _ mem)

/-- The checked client and the instance are independent of argv. All
dictionaries are checked. Only rows of selected draws enter this
pre-handler traversal bound. The client program is supplied separately. -/
theorem sound [DecidableEq Key] (d : Dispatch) (δ : Decls n Key Atom)
    (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (body : RecursiveExecution.Program n Key Atom) (out : Artifact δ Γ α)
    (σ : Assignment n Key α) (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (env : OperationalTyping.Env (PartialEvaluation.Result n Key Atom) (FieldInference.shapes Γ))
    (depth : Nat) (valid : ValidDecls δ)
    (ok : infer δ p Γ ctx (client doc d.requirements body) = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧
    (∀ f x, (f, x) ∈ trace doc d.requirements →
      Resolved δ σ ((request f x).subst σ.nominal)) ∧
    ∀ args f, .draw f ∈ d.select args →
      (∀ x ∈ leaves doc, Resolved δ σ ((request f x).subst σ.nominal)) ∧
      ∀ o, (row f doc).eval (algebra n Key) (rows σ) o →
        ∃ x, (f, x) ∈ trace doc d.requirements ∧
          (x.embedding.eval (algebra n Key) (fun v => (σ.outer v).2) o ∨
           σ.row ((request f x).subst σ.nominal) o) := by
  obtain ⟨safe, resolved, bound⟩ := Manuscript.sound doc d.requirements
    δ p Γ ctx body out σ c env depth valid ok typed inputs
  refine ⟨safe, resolved, ?_⟩
  intro args f h
  have reachable := selected d args _ h
  exact ⟨fun x hx => resolved f x ((occurs doc _ f x).mpr ⟨reachable, hx⟩),
    fun o ho => (bound f o).mp ⟨reachable, ho⟩⟩

end Dispatch
end Yulang.UnifiedInference.QualifiedExecution.Manuscript
