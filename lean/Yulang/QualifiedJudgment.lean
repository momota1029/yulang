import Yulang.QualifiedJudgmentMethods
import Yulang.QualifiedExecution

/-! Static exactness of the published qualified scheme, including
preparation failure. The library has a layout derivation for every
entry. Each reachable dictionary has a resolved goal and a typed body.
The client uses the caller's own interpretation of the outer slots. -/
namespace Yulang.UnifiedInference.QualifiedJudgment

open DictionaryParameters
open FieldInference (Layout shapes)
open QualifiedExecution (Source inferWith scheme)
open RecursiveExecution (Ctx Stage)
open OperationPackets (Interface Protocol)
open InfiniteOperationalCorrespondence (CoreComp)

variable {n : Nat} {Key Atom α : Type}

/-- The source judgment does not mention a catalog, a generated formula,
the runtime environment or the success of inference. -/
structure Typing (δ : Decls n Key Atom) (σ : Assignment n Key α) (api : Interface n Key Atom)
    (s : Support n Key Atom) (helpers : Captures n Key) (stage : Stage n Key Atom)
    (Γ : List Layout) (bs : Bindings n Key) (src : Source n Key Atom)
    (layout : Layout) (c : CoreComp n Key) : Prop where
  library : Library δ s
  methods : Methods δ σ api s helpers src.requires
  client : RecursiveJudgment.Typing stage 0 δ.core api (extend δ src.requires Γ)
    (arguments δ σ σ.nominal src.requires bs) src.body layout c

variable {δ : Decls n Key Atom} {σ : Assignment n Key α} {p : Protocol Key Atom α}
variable {Γ : List Layout} {bs : Bindings n Key} {ctx : Ctx n Key (Nat ⊕ α)}
variable {frame : MethodFrame n p} {helpers : Captures n Key} {stage : Stage n Key Atom}
variable {src : Source n Key Atom} {out : QualifiedExecution.Artifact δ Γ α}
variable {layout : Layout} {c : CoreComp n Key}
variable [DecidableEq Key]

/-- Fix arbitrary statically matching bindings for both scopes. -/
theorem inferWith_iff_at (valid : ValidDecls δ) (related : Agrees δ σ p σ.nominal ctx bs)
    (agree : ∀ θ, Agrees δ σ p θ frame.ctx (helpers θ)) :
    (∃ out, inferWith δ p Γ ctx src frame stage = some out ∧ out.client.layout = layout ∧
      QualifiedExecution.Instance δ (scheme δ Γ out) σ c) ↔
    Typing δ σ (p.eval σ.outer) (support frame) helpers stage Γ bs src layout c := by
  have client := RecursiveJudgment.inferUsing_iff (stage := stage) (depth := 0) (δ := δ.core)
    (Γ := extend δ src.requires Γ) (context_agrees related src.requires) src.body layout c
  rw [protocol_eq] at client
  constructor
  · rintro ⟨out, ok, same, typed⟩
    unfold inferWith at ok
    obtain ⟨cat, ready, next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨compiled, checked, eq⟩ := Option.bind_eq_some_iff.mp next
    cases Option.some.inj eq
    exact ⟨prepare_iff.mp ⟨cat, ready⟩, (methods_iff valid ready agree).mp typed.1,
      client.mp ⟨compiled, checked, same, typed.2⟩⟩
  · intro typed
    obtain ⟨cat, ready⟩ := prepare_iff.mpr typed.library
    obtain ⟨compiled, checked, same, solution⟩ := client.mpr typed.client
    refine ⟨⟨src.requires, cat, compiled⟩, ?_, same,
      (methods_iff valid ready agree).mpr typed.methods, solution⟩
    simp [inferWith, ready, checked]

/-- Helpers are local to the implementation. The caller supplies only
the interpretation of its own outer bindings. -/
theorem inferWith_iff (valid : ValidDecls δ) (related : Agrees δ σ p σ.nominal ctx bs) :
    (∃ out, inferWith δ p Γ ctx src frame stage = some out ∧ out.client.layout = layout ∧
      QualifiedExecution.Instance δ (scheme δ Γ out) σ c) ↔
    ∃ helpers, (∀ θ, Agrees δ σ p θ frame.ctx (helpers θ)) ∧
      Typing δ σ (p.eval σ.outer) (support frame) helpers stage Γ bs src layout c := by
  constructor
  · intro h
    obtain ⟨helpers, agree⟩ := captures_exist δ σ frame
    exact ⟨helpers, agree, (inferWith_iff_at valid related agree).mp h⟩
  · rintro ⟨helpers, agree, typed⟩
    exact (inferWith_iff_at valid related agree).mpr typed

theorem inferWith_exact (valid : ValidDecls δ)
    (ok : inferWith δ p Γ ctx src frame stage = some out)
    (related : Agrees δ σ p σ.nominal ctx bs) (c : CoreComp n Key) :
    QualifiedExecution.Instance δ (scheme δ Γ out) σ c ↔
    ∃ helpers, (∀ θ, Agrees δ σ p θ frame.ctx (helpers θ)) ∧
      Typing δ σ (p.eval σ.outer) (support frame) helpers stage Γ bs src out.client.layout c := by
  rw [← inferWith_iff valid related]
  simp [ok]

/-- For a closed client with ordinary methods even the static
context-agreement conditions disappear. -/
theorem closed_iff (valid : ValidDecls δ) :
    (∃ out, QualifiedExecution.infer δ p [] [] src = some out ∧ out.client.layout = layout ∧
      QualifiedExecution.Instance δ (scheme δ [] out) σ c) ↔
    Typing δ σ (p.eval σ.outer) ⟨[], fun _ => RecursiveExecution.unchanged⟩ (fun _ => [])
      RecursiveExecution.unchanged [] [] src layout c :=
  inferWith_iff_at (frame := bare) (stage := RecursiveExecution.unchanged)
    (helpers := fun _ => []) valid (RecursiveEffects.EnvRel.nil _ _ _ _)
    (fun _ => RecursiveEffects.EnvRel.nil _ _ _ _)

end Yulang.UnifiedInference.QualifiedJudgment
