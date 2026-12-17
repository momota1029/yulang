import Yulang.SccCache
import Yulang.QualifiedCompression
import Yulang.QualifiedJudgmentExecution

/-! Shared projection, method preparation and public constraints.

Start with `Equivalent` below. Use `automatic` with the original finite
graphs, or `checked` with a supplied pair of accepted traces. Both yield
the same guarantees as `QualifiedJudgment`, on the original assignment.
No graph is assumed to describe the other slots of an assignment. -/
namespace Yulang.UnifiedInference.QualifiedOptimization

open DictionaryParameters
open QualifiedExecution (Source Artifact Scheme inferWith scheme runShared)
open QualifiedJudgment (Agrees Typing Guarantee support)
open RecursiveExecution (Stage Ctx)
open OperationPackets (Protocol)
open FieldInference (Layout)
open InfiniteOperationalCorrespondence (CoreComp CoreType)
open SccProjection (Ports Input)
open QualifiedSession (chunks prepareParts freeze compress publish)

variable {n : Nat} {Key Atom α β : Type} [DecidableEq Key]

abbrev Answer (δ : Decls n Key Atom) (Γ : List Layout) (α : Type) :=
  Option (Artifact δ Γ α × Scheme n Key α)

/-- Build the catalog and its compressed method formulas outside the
client function. Preserve the original code and publish the compressed
client formula. Both halves of the catalog must succeed. -/
def compile (δ : Decls n Key Atom) (p : Protocol Key Atom α) (frame : MethodFrame n p) (cut : Nat) :=
  let parts := chunks cut δ.library.cores
  let methods := (prepareParts δ p frame parts).map fun cat =>
    (cat, freeze (parts.1 ++ parts.2) (schemas δ cat))
  fun (stage : Stage n Key Atom) (Γ : List Layout) (ctx : Ctx n Key (Nat ⊕ α))
      (src : Source n Key Atom) => (do
    let (cat, compressed) ← methods
    let client ← RecursiveExecution.inferUsing stage 0 δ.core (liftProtocol p)
      (extend δ src.requires Γ) (context src.requires ctx) src.body
    return (⟨src.requires, cat, client⟩, ⟨src.requires, compressed, compress client.scheme⟩)
    : Option (Artifact δ Γ α × Scheme n Key α))

variable (δ : Decls n Key Atom) (p : Protocol Key Atom α) (frame : MethodFrame n p)
    (cut : Nat) (stage : Stage n Key Atom) (Γ : List Layout) (ctx : Ctx n Key (Nat ⊕ α))
    (src : Source n Key Atom)

theorem compile_eq :
    compile δ p frame cut stage Γ ctx src =
      (inferWith δ p Γ ctx src frame stage).map fun out => (out, publish cut δ (scheme δ Γ out)) := by
  unfold compile inferWith
  dsimp only
  rw [QualifiedSession.prepare_exact]
  cases prepareUsing δ p frame δ.library.cores with
  | none => rfl
  | some cat =>
    cases RecursiveExecution.inferUsing stage 0 δ.core (liftProtocol p)
      (extend δ src.requires Γ) (context src.requires ctx) src.body <;> rfl

/-- Only the static and operational consequences require valid declarations.
The successful artifact, errors, instance sets and shared executions agree
even for an uninhabited context. -/
structure Equivalent (result : Answer δ Γ α) (fast original : Assignment n Key α) : Prop where
  assignment : fast = original
  failure : result = none ↔ inferWith δ p Γ ctx src frame stage = none
  success : ∀ out, (∃ publicScheme, result = some (out, publicScheme)) ↔
    inferWith δ p Γ ctx src frame stage = some out
  instances : ∀ out publicScheme, result = some (out, publicScheme) →
    ∀ (σ : Assignment n Key α) c,
      QualifiedExecution.Instance δ publicScheme σ c ↔
      QualifiedExecution.Instance δ (scheme δ Γ out) σ c
  typing : ValidDecls δ → ∀ bs, Agrees δ original p original.nominal ctx bs →
    ∀ layout c, (∃ out publicScheme, result = some (out, publicScheme) ∧ out.client.layout = layout ∧
      QualifiedExecution.Instance δ publicScheme fast c) ↔
      ∃ helpers, (∀ θ, Agrees δ original p θ frame.ctx (helpers θ)) ∧
        Typing δ original (p.eval original.outer) (support frame) helpers stage Γ bs src layout c
  shared : ∀ out env other k, runShared δ Γ out fast env other k =
    QualifiedExecution.run δ Γ out original env k
  guarantee : ValidDecls δ → ∀ out publicScheme, result = some (out, publicScheme) →
    ∀ c, QualifiedExecution.Instance δ publicScheme fast c →
      ∃ helpers, Guarantee δ p frame stage Γ ctx src out original c helpers

/-- No SCC assumption is needed to compress and share the library. -/
theorem session (σ : Assignment n Key α) :
    Equivalent δ p frame stage Γ ctx src (compile δ p frame cut stage Γ ctx src) σ σ := by
  rw [compile_eq]
  constructor
  · rfl
  · simp
  · intro out
    cases inferWith δ p Γ ctx src frame stage <;> simp
  · intro out publicScheme success τ c
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp success
    cases eq
    exact QualifiedSession.instance_iff _ _ _ _ _
  · intro valid bs related layout c
    rw [← QualifiedJudgment.inferWith_iff valid related]
    constructor
    · rintro ⟨out, publicScheme, success, same, typed⟩
      obtain ⟨_, checked, eq⟩ := Option.map_eq_some_iff.mp success
      cases eq
      exact ⟨_, checked, same, (QualifiedSession.instance_iff _ _ _ _ _).mp typed⟩
    · rintro ⟨out, checked, same, typed⟩
      exact ⟨out, _, by rw [checked]; rfl, same,
        (QualifiedSession.instance_iff cut _ _ _ _).mpr typed⟩
  · exact fun out env other k => QualifiedExecution.runShared_eq δ Γ out σ env other k
  · intro valid out publicScheme success c typed
    obtain ⟨_, checked, eq⟩ := Option.map_eq_some_iff.mp success
    cases eq
    exact QualifiedJudgment.soundWith valid checked
      ((QualifiedSession.instance_iff _ _ _ _ _).mp typed)

variable (v : Nat → CoreType n Key) (r : Nat → RecursiveRows.SetRow n Key)
    (instantiate : (β → CoreComp n Key) → Assignment n Key α)

/-- `instantiate` is an arbitrary function of all projected reads. It can
also close over any unprojected slots. Using exactly the same function
on the two sides is essential. -/
theorem automatic (d : Input β) (valid : d.Valid) :
    Equivalent δ p frame stage Γ ctx src (compile δ p frame cut stage Γ ctx src)
      (instantiate (d.ports.shared v r)) (instantiate (d.reference v r)) := by
  rw [d.shared_eq valid]
  exact session δ p frame cut stage Γ ctx src _

/-- The same interface for external traces. They may also eliminate
aliases or empty components if both original seed lists are preserved. -/
theorem checked (ports : Ports β) (ok : ports.Valid) :
    Equivalent δ p frame stage Γ ctx src (compile δ p frame cut stage Γ ctx src)
      (instantiate (ports.shared v r)) (instantiate (ports.eval false v r)) := by
  rw [Ports.shared_eq ok]
  exact session δ p frame cut stage Γ ctx src _

end Yulang.UnifiedInference.QualifiedOptimization
