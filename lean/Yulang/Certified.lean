import Yulang.Assured

/-!
# Main result for the resolved language

Read `Contract` and `verified`. Each clause is about the *same* compiler
result. The first three need no type or success assumption (the third
ranges over every emitted artifact). The last two relate that result
to the declarative rules and to all finite interactions with the code.

* `AssuredContext` separates declarations from the caller's environment.
* `AssuredInference` relates the accelerated solver to the reference.
* `AssuredCode` compares launching and observing the two machines.
* `AssuredPrefix` specifies the safety property of concrete responses.
* `Assured` proves the reference theorem, then transports it to the code.

This module has no dependency on compiler test data. See `ASSURANCE.md`
for the separate correspondence checks at the Rust boundary.
-/
namespace Yulang.UnifiedInference.Certified

open ArrowPackets ArrowPackets.Windows ArrowPackets.Windows.Image
open DictionaryParameters (ValidDecls)
open Session (Client)

variable {n : Nat} {Key α : Type} [DecidableEq Key]

structure Contract (Δ : Declarations n Key α) (Γ : Context n Key α)
    (e : Expr n Key) (out : Option (Output n Key α)) : Prop where
  failure : out = none ↔ referenceInfer Δ Γ e = none
  instances : ∀ σ c, Accepts Δ σ out c ↔ Describes Δ σ (referenceInfer Δ Γ e) c
  behavior : ∀ I, out = some I → ∀ σ env,
    (run Δ I.code σ env = none ↔ referenceRun Δ Γ e σ env = none) ∧
    ∀ transcript head,
      (∃ s, run Δ I.code σ env = some s ∧ Image.Dialogue I.code.runtime transcript s head) ↔
      ∃ x, referenceRun Δ Γ e σ env = some x ∧ Reference (machine Δ.lib) transcript x head
  typing : ∀ σ bs c, ValidDecls Δ.dictionaries → Related Δ Γ σ bs →
    (Accepts Δ σ out c ↔ Typing Δ Γ e σ bs c)
  safety : ∀ I σ c env depth, ValidDecls Δ.dictionaries → out = some I →
    Instance Δ σ I.scheme c → EnvRel Δ Γ σ env →
    SafePrefix I.code.runtime (Δ.protocol.eval σ.outer) depth (run Δ I.code σ env) c.1 c.2

variable (Δ : Declarations n Key α) (Γ : Context n Key α) (e : Expr n Key)
    (left right : List (Client n Key Word α)) (cut : Nat)

/-- `cut` and the neighboring jobs are arbitrary optimization parameters. -/
theorem verified : Contract Δ Γ e (infer Δ Γ e left right cut) := by
  obtain ⟨failure,instances⟩ := equivalent left right Δ Γ e cut
  refine ⟨failure,instances,?_,?_,?_⟩
  · intro I ok σ env
    rw [planned Δ Γ e left right ok]
    exact ⟨link_failed Δ Γ e σ left right env,observations Δ Γ e σ left right env⟩
  · intro σ bs c valid related
    exact (instances σ c).trans (reference_iff e valid related)
  · intro I σ c env depth
    exact sound depth

/-- Client reuse can change representation but cannot change whether
inference fails, a permissible instance, or a transcript. -/
theorem interchangeable {a b : Option (Output n Key α)}
    (first : Contract Δ Γ e a) (second : Contract Δ Γ e b) :
    (a = none ↔ b = none) ∧ (∀ σ c, Accepts Δ σ a c ↔ Accepts Δ σ b c) ∧
    ∀ i j, a = some i → b = some j → ∀ σ env,
      (run Δ i.code σ env = none ↔ run Δ j.code σ env = none) ∧
      ∀ ts head,
        (∃ s, run Δ i.code σ env = some s ∧ Image.Dialogue i.code.runtime ts s head) ↔
        ∃ t, run Δ j.code σ env = some t ∧ Image.Dialogue j.code.runtime ts t head := by
  refine ⟨first.failure.trans second.failure.symm,
    fun σ c => (first.instances σ c).trans (second.instances σ c).symm,?_⟩
  intro i j hi hj σ env
  obtain ⟨f,runA⟩ := first.behavior i hi σ env
  obtain ⟨g,runB⟩ := second.behavior j hj σ env
  exact ⟨f.trans g.symm,fun ts h => (runA ts h).trans (runB ts h).symm⟩

end Yulang.UnifiedInference.Certified
