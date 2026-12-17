import Yulang.Assurance
import Yulang.QualifiedOptimization

/-! Optimizing a §6 compilation. The reference judgment and evaluator
are those of `Assurance`. The compiler here shares method preparation and
compresses existential constraints. A checked projection can be composed
with this result at `projected` below. -/
namespace Yulang.UnifiedInference.Assurance

open DictionaryParameters
open FieldInference (Layout)
open OperationalTyping (Env)
open InfiniteOperationalCorrespondence (CoreComp)
open RecursiveExecution (Ctx)
open QualifiedExecution (Source Artifact scheme runShared)
open QualifiedExecution.ProductPackets
open QualifiedJudgment (Guarantee)

variable {n : Nat} {Key Leaf α : Type} [DecidableEq Key]
variable {sig : QualifiedExecution.ProductPackets.Signature Key α} {keys : List Key}
  {tag : Leaf → Inference.Base} {δ : Decls n Key (Data Leaf)} {Γ : List Layout}
  {ctx : Ctx n Key (Nat ⊕ α)} {src : Source n Key (Data Leaf)}
  {out : Artifact δ (layouts sig keys Γ) α} {σ : Assignment n Key α} {c : CoreComp n Key}

open QualifiedSession (chunks publish compress)
variable {cut : Nat} {s : QualifiedExecution.Scheme n Key α} {env : Registers n Key Leaf Γ}

/-- Submit the client only after preparing the split catalog once. -/
def build (δ : Decls n Key (Data Leaf)) (sig : Signature Key α) (keys : List Key)
    (tag : Leaf → Inference.Base) (cut : Nat) (Γ : List Layout) (ctx : Ctx n Key (Nat ⊕ α))
    (src : Source n Key (Data Leaf)) :=
  QualifiedOptimization.compile δ (protocol tag sig) (methodFrame sig keys tag) cut
    (conversion sig keys src.requires.length) (layouts sig keys Γ)
    (extendCtx (slots sig keys) ctx) src

/-- Equality of failure and of successful code. Only the published scheme
is changed. This equality needs no well-formedness hypothesis. -/
theorem algorithm :
    build δ sig keys tag cut Γ ctx src =
      (compile sig keys tag δ Γ ctx src).map fun out =>
        (out, publish cut δ (scheme δ (layouts sig keys Γ) out)) :=
  QualifiedOptimization.compile_eq _ _ _ _ _ _ _ _

/-- Size bounds concern method occurrences and existential variables,
not the elapsed time of graph search or the size of the Rust binary. -/
theorem resources (ok : build δ sig keys tag cut Γ ctx src = some (out, s)) :
    let parts := chunks cut δ.library.cores
    let original := scheme δ (layouts sig keys Γ) out
    (parts.1 ++ parts.2).Nodup ∧
    (∀ i, i ∈ parts.1 ++ parts.2 ↔ i ∈ δ.library.cores) ∧
    s.requires = original.requires ∧
    Projection.locals s.result ≤ Projection.locals original.result ∧
    ∀ i, s.methods i = (original.methods i).map compress ∧
      ∀ method, original.methods i = some method →
        Projection.locals (compress method) ≤ Projection.locals method := by
  rw [algorithm] at ok
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  have once := QualifiedSession.once cut δ.library.cores
  exact ⟨once.1, once.2, rfl, QualifiedSession.slots_le _, fun i =>
    ⟨QualifiedSession.method_eq _ _ _ i, fun _ _ => QualifiedSession.slots_le _⟩⟩

/-- Every original assignment is quantified here, including assignments
which differ on method outputs or on the effects of a callback. -/
theorem instance_iff (ok : build δ sig keys tag cut Γ ctx src = some (out, s)) :
    QualifiedExecution.Instance δ s σ c ↔
      QualifiedExecution.Instance δ (scheme δ (layouts sig keys Γ) out) σ c := by
  rw [algorithm] at ok
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  exact QualifiedSession.instance_iff _ _ _ _ _

/-- Exactness against the judgment without assuming either compiler succeeds. -/
theorem optimized_iff {l} (valid : ValidDecls δ)
    (inputs : QualifiedExecution.EnvRel δ (protocol tag sig) Γ ctx σ env) :
    (∃ out s, build δ sig keys tag cut Γ ctx src = some (out, s) ∧ out.client.layout = l ∧
      QualifiedExecution.Instance δ s σ c) ↔ Judgment δ sig keys tag Γ ctx src σ env l c := by
  rw [← exact_iff valid inputs]
  constructor
  · rintro ⟨result, pub, computed, layout, typed⟩
    have same := (instance_iff computed).mp typed
    rw [algorithm] at computed
    obtain ⟨_, success, eq⟩ := Option.map_eq_some_iff.mp computed
    cases eq
    exact ⟨_, success, layout, same⟩
  · rintro ⟨result, success, layout, typed⟩
    exact ⟨result, _, by rw [algorithm, success]; rfl, layout,
      (QualifiedSession.instance_iff cut _ _ _ _).mpr typed⟩

/-- The same §6 guarantee for the faster algorithm. No solver validation
or proof of equivalence is required from the client. -/
theorem optimized (valid : ValidDecls δ)
    (ok : build δ sig keys tag cut Γ ctx src = some (out, s))
    (typed : QualifiedExecution.Instance δ s σ c)
    (inputs : QualifiedExecution.EnvRel δ (protocol tag sig) Γ ctx σ env) :
    SafePrefix δ sig keys tag Γ ctx src out σ env c := by
  have same := (instance_iff ok).mp typed
  rw [algorithm] at ok
  obtain ⟨_, success, eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  exact sound valid success same inputs

/-- Value and row projections can drive the whole assignment, including
the nominal goal substitution. Both computations use the same consumer.
Validity covers just these two graphs and their chosen interface, not
the translation from source syntax to that interface. -/
theorem projected {β : Type} (ports : SccProjection.Ports β) (accepted : ports.Valid)
    (values : Nat → InfiniteOperationalCorrespondence.CoreType n Key)
    (rows : Nat → RecursiveRows.SetRow n Key)
    (fill : (β → CoreComp n Key) → Assignment n Key α) (valid : ValidDecls δ)
    (ok : build δ sig keys tag cut Γ ctx src = some (out, s))
    (typed : QualifiedExecution.Instance δ s (fill (ports.shared values rows)) c)
    (inputs : QualifiedExecution.EnvRel δ (protocol tag sig) Γ ctx
      (fill (ports.eval false values rows)) env) :
    fill (ports.shared values rows) = fill (ports.eval false values rows) ∧
    SafePrefix δ sig keys tag Γ ctx src out (fill (ports.shared values rows)) env c := by
  rw [ports.shared_eq accepted] at typed ⊢
  exact ⟨rfl, optimized valid ok typed inputs⟩

end Yulang.UnifiedInference.Assurance
