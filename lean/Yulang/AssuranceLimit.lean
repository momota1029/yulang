import Yulang.AssuranceOptimization
import Yulang.ProviderLink

/-!
Keep §6 safety for every typed environment. Agreement across increasing
unfoldings is a stronger assertion. The implementation below discharges
the extra condition for closed code and for linked providers, including
higher-order slots. See `ExternalCut.counterexample` for the reason
that typing alone cannot imply this agreement for arbitrary hosts.
-/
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


open RecursiveExecution (ExtEnv Observed)
open PartialEvaluation (Good Result)
variable {env : Registers n Key Leaf Γ} {cut : Nat} {s : QualifiedExecution.Scheme n Key α}

/-- The same computation at every choice of unrelated cache roots.
No missing link is interpreted as a cut. No common bound for all
reply paths is required. -/
structure Observations (δ : Decls n Key (Data Leaf)) (sig : Signature Key α)
    (keys : List Key) (tag : Leaf → Inference.Base) (Γ : List Layout)
    (out : Artifact δ (layouts sig keys Γ) α) (σ : Assignment n Key α)
    (env : Registers n Key Leaf Γ) (c : CoreComp n Key)
    (seq : Nat → Result n Key (Data Leaf) out.client.layout.shape) : Prop where
  linked : ∀ other k, shared sig keys δ Γ out σ env other k = some (seq k)
  answers : ∀ answers t, Observed ((protocol tag sig).eval σ.outer) seq answers t →
    Good ((protocol tag sig).eval σ.outer) c t
  limits : ExtEnv env env → RecursiveExecution.Limit.Behavior ((protocol tag sig).eval σ.outer) c seq

/-- Four hypotheses. Even a host that can observe a cut has typed
responses on every permitted path. -/
theorem observations (valid : ValidDecls δ)
    (ok : compile sig keys tag δ Γ ctx src = some out)
    (typed : QualifiedExecution.Instance δ (scheme δ (layouts sig keys Γ) out) σ c)
    (inputs : QualifiedExecution.EnvRel δ (protocol tag sig) Γ ctx σ env) :
    SafePrefix δ sig keys tag Γ ctx src out σ env c ∧
      ∃ seq, Observations δ sig keys tag Γ out σ env c seq := by
  have guarantee := sound valid ok typed inputs
  obtain ⟨term, all⟩ := guarantee.client
  let run := execute sig keys δ Γ out σ env
  have present (k : Nat) : (run k).isSome := by
    obtain ⟨v, ran, _⟩ := execute_good valid ok typed inputs k
    exact Option.isSome_iff_exists.mpr ⟨v, ran⟩
  let seq := fun k => (run k).get (present k)
  have eq (k : Nat) : execute sig keys δ Γ out σ env k = some (seq k) :=
    Option.eq_some_of_isSome (present k)
  have real (other k) : shared sig keys δ Γ out σ env other k = some (seq k) :=
    (shared_eq other k).trans (eq k)
  have prefixAt (d k : Nat) : RecursiveExecution.Prefix ((protocol tag sig).eval σ.outer) c d (seq k) := by
    obtain ⟨_, _, eval, obs⟩ := all [] k
    rw [Option.some.inj ((real [] k).symm.trans eval)]
    exact (observe_iff ..).mp (obs d)
  refine ⟨guarantee, seq, real, fun _ _ => RecursiveExecution.Limit.observed prefixAt, fun ext =>
    ⟨?_, fun k => RecursiveExecution.Limit.good_of_all fun d => prefixAt d k⟩⟩
  intro k m larger
  have more := execute_mono (σ := σ) ok larger ext
  rw [eq, eq, Option.rel_some_some] at more
  exact more

theorem optimized_observations (valid : ValidDecls δ)
    (ok : build δ sig keys tag cut Γ ctx src = some (out,s))
    (typed : QualifiedExecution.Instance δ s σ c)
    (inputs : QualifiedExecution.EnvRel δ (protocol tag sig) Γ ctx σ env) :
    SafePrefix δ sig keys tag Γ ctx src out σ env c ∧
      ∃ seq, Observations δ sig keys tag Γ out σ env c seq := by
  have member := (instance_iff ok).mp typed
  rw [algorithm] at ok
  obtain ⟨_, checked, eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  exact observations valid checked member inputs

/-- The unbounded clause has no additional premise for closed programs. -/
theorem closed {artifact : Artifact δ (layouts sig keys []) α} (valid : ValidDecls δ)
    (ok : build δ sig keys tag cut [] ctx src = some (artifact,s))
    (typed : QualifiedExecution.Instance δ s σ c)
    (inputs : QualifiedExecution.EnvRel δ (protocol tag sig) [] ctx σ Env.nil) :
    SafePrefix δ sig keys tag [] ctx src artifact σ Env.nil c ∧
      ∃ seq, Observations δ sig keys tag [] artifact σ Env.nil c seq ∧
        ∀ depth, RecursiveExecution.Limit.Safe ((protocol tag sig).eval σ.outer) c depth seq := by
  obtain ⟨guard, seq, obs⟩ := optimized_observations valid ok typed inputs
  exact ⟨guard, seq, obs, (obs.limits (fun i => nomatch i)).safe⟩

/-- Vary the bounds of the client and providers independently. Every
monotone choice gives safe observations. All sharing contexts still
run the very same client code with the same hidden arguments. -/
theorem linked (sources : Providers δ sig tag Γ ctx)
    (valid : ValidDecls δ) (typed : sources.Typed σ)
    (ok : build δ sig keys tag cut Γ ctx src = some (out,s))
    (client : QualifiedExecution.Instance δ s σ c) :
    ∃ envs frames, sources.Provides σ envs ∧ Linked sig keys tag δ Γ ctx out σ c envs frames ∧
      (∀ i, SafePrefix δ sig keys tag Γ ctx src out σ (envs i) c) ∧
      ∀ u v : Nat → Nat, (∀ i j, i ≤ j → u i ≤ u j) → (∀ i j, i ≤ j → v i ≤ v j) →
        RecursiveExecution.Limit.Behavior ((protocol tag sig).eval σ.outer) c
          (s := out.client.layout.shape)
          (fun k => RecursiveExecution.run (v k) (frames (u k) (v k)) out.client.code) := by
  have member := (instance_iff ok).mp client
  rw [algorithm] at ok
  obtain ⟨_, checked, eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  obtain ⟨envs, frames, supplied, link⟩ := sources.connect valid typed checked member
  exact ⟨envs, frames, supplied, link,
    fun i => sound valid checked member (supplied.inputs i),
    fun u v up vp => ⟨fun i j le => link.run_mono (up i j le) (vp i j le),
      fun k => link.good (u k) (v k)⟩⟩

end Yulang.UnifiedInference.Assurance
