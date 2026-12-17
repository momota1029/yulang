import Yulang.AssuredPrefix

/-!
# Finite-prefix safety for the resolved higher-order language

Read `sound` first. Its four inputs are declaration validity, successful
inference, an arbitrary public instance and a related caller environment.
The declaration table can contain mutually recursive functions. Their
behavior is checked by the scheme, not by the environment relation.

1. `reference_sound` establishes safety on the ordinary job machine.
2. `equivalent`, `start_eq` and `observations` justify the optimized
   constraint preparation, linker and shared-stack execution.
3. `sound` transfers the guarantee to *the actual emitted code*, at
   any finite depth. `closed` derives the input relation for an empty Γ.

The resolved syntax is `Expr`, `Program` and `Term`. This is not a
correctness theorem for arbitrary parsing, native code, or Rust extraction.
-/
namespace Yulang.UnifiedInference.Certified

open ArrowPackets ArrowPackets.Windows ArrowPackets.Windows.Image
open DictionaryParameters (Decls Assignment ValidDecls)
open OperationPackets (Protocol Interface)
open InfiniteOperationalCorrespondence (CoreType CoreComp)
open QualifiedJudgment (Agrees Bindings)
open QualifiedExecution (Scheme)
open Session (Client Call)

variable {n : Nat} {Key α : Type}


variable [DecidableEq Key] {Δ : Declarations n Key α} {Γ : Context n Key α}
    {e : Expr n Key} {σ : Assignment n Key α} {env : Env n Key}
    {c : CoreComp n Key} {I : Output n Key α}
    {left right : List (Client n Key Word α)} {cut : Nat}

theorem reference_sound (valid : ValidDecls Δ.dictionaries)
    (inferred : Describes Δ σ (referenceInfer Δ Γ e) c)
    (given : EnvRel Δ Γ σ env) :
    Link.Runs (machine Δ.lib) (Δ.protocol.eval σ.outer) c (referenceRun Δ Γ e σ env) := by
  obtain ⟨bs,rel,inputs⟩ := given
  obtain ⟨checked,body⟩ := (reference_iff _ valid rel).mp inferred
  exact (Assurance.Typing.execute body (lift_inputs checked inputs)).2

def run (Δ : Declarations n Key α) (code : Code n Key) (σ : Assignment n Key α)
    (env : Env n Key) :=
  Code.run σ code Δ.dictionaries env

theorem implement (ok : infer Δ Γ e left right cut = some I)
    (safe : Link.Runs (machine Δ.lib) (Δ.protocol.eval σ.outer) c (referenceRun Δ Γ e σ env)) :
    ∃ first, run Δ I.code σ env = some first ∧
      referenceRun Δ Γ e σ env = some first.read ∧
      Image.SafeState I.code.runtime (Δ.protocol.eval σ.outer) c first := by
  obtain ⟨j,launch,paths⟩ := safe
  have code := planned Δ Γ e left right ok
  rw [code,run,start_eq Δ Γ,launch]
  refine ⟨Windows.start j,rfl,?_,?_⟩
  · exact congrArg some (Windows.start_eq j).symm
  · apply Image.safety
    rw [Windows.start_eq]
    exact paths _ .refl

theorem sound (depth : Nat)
    (valid : ValidDecls Δ.dictionaries)
    (ok : infer Δ Γ e left right cut = some I)
    (instanceOf : Instance Δ σ I.scheme c)
    (given : EnvRel Δ Γ σ env) :
    SafePrefix I.code.runtime (Δ.protocol.eval σ.outer) depth (run Δ I.code σ env) c.1 c.2 := by
  have specification := (equivalent left right Δ Γ e cut).2 σ c
  have safe := reference_sound valid (specification.mp ⟨I,ok,instanceOf⟩) given
  obtain ⟨first,launch,_,typed⟩ := implement ok safe
  exact ⟨first,launch,safe_prefix typed depth⟩

theorem closed (depth : Nat)
    (valid : ValidDecls Δ.dictionaries)
    (ok : infer Δ [] e left right cut = some I)
    (instanceOf : Instance Δ σ I.scheme c) :
    SafePrefix I.code.runtime (Δ.protocol.eval σ.outer) depth (run Δ I.code σ []) c.1 c.2 :=
  sound depth valid ok instanceOf (empty Δ σ)

end Yulang.UnifiedInference.Certified
