import Yulang.BindingClauses

/-! §6.3. A default method with one unconditional, universally quantified
instance has a single body. Its role may require a binary dictionary with
a fixed format and the method receiver as key. This is a premise of the
method. Selecting the universal instance never recursively selects itself. -/
namespace Yulang.UnifiedInference.QualifiedExecution.FixedReceiver

open DictionaryParameters
open Roles (Goal)
open FieldInference (Layout)
open BindingClauses (shift additional union_exact)

structure Premise where
  role : Nat
  format : Nat

def goal (receiver : Nat) (d : Premise) : Goal :=
  ⟨d.role, [.app d.format [], .var receiver]⟩

variable {n : Nat} {Key Atom α : Type} [DecidableEq Key]
    (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
    (Γ : List Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (receiver : Nat) (ds : List Premise) (src : Source n Key Atom)

/-- Dictionary slots follow the body requirements. No application of the
formatter or evaluation of the delayed manuscript is added to the body. -/
def elaborate : Option (Artifact δ Γ α) :=
  let extras := additional src.requires (ds.map (goal receiver))
  match shift extras.length src.requires.length src.body with
  | none => none
  | some body => infer δ p Γ ctx ⟨src.requires ++ extras, body⟩

theorem sound (out : Artifact δ Γ α) (σ : Assignment n Key α)
    (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (env : OperationalTyping.Env (PartialEvaluation.Result n Key Atom) (FieldInference.shapes Γ))
    (depth : Nat) (valid : ValidDecls δ)
    (ok : elaborate δ p Γ ctx receiver ds src = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧ RecursiveExecution.LinkedDecls δ.core ∧
    (∀ q, q ∈ out.requires ↔ q ∈ src.requires ∨ ∃ d ∈ ds, goal receiver d = q) ∧
    (∀ d ∈ ds, Resolved δ σ ((goal receiver d).subst σ.nominal)) := by
  simp only [elaborate] at ok
  split at ok
  · contradiction
  rename_i body _
  let qs := src.requires ++ additional src.requires (ds.map (goal receiver))
  obtain ⟨safe, resolved, linked⟩ := QualifiedExecution.sound δ p Γ ctx ⟨qs,body⟩ out σ c env
    depth valid ok typed inputs
  have same : out.requires = qs := by
    unfold infer at ok
    obtain ⟨_, _, next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp next
    cases Option.some.inj eq
    rfl
  refine ⟨safe, linked, ?_, ?_⟩
  · intro q
    rw [same, union_exact, List.mem_map]
  · intro d member
    exact resolved _ (.root _ ((union_exact _ _ _).mpr (.inr (List.mem_map_of_mem member))))

end Yulang.UnifiedInference.QualifiedExecution.FixedReceiver
