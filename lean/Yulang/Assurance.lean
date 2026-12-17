import Yulang.AssuranceMethods

/-! §6 for resolved recursive programs with qualified dictionaries and
product requests. Read `Judgment`, `SafePrefix`, `exact_iff`, then `sound`.
For the optimized implementation see `AssuranceOptimization`. -/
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

open QualifiedJudgment (Agrees Typing support)

variable {env : Registers n Key Leaf Γ}

/-- Declarative judgments for every group of the program. The adapters
are determined by the protocol. No successful run or inferred scheme
occurs in this predicate. -/
def Judgment (δ : Decls n Key (Data Leaf)) (sig : Signature Key α) (keys : List Key)
    (tag : Leaf → Inference.Base) (Γ : List Layout) (ctx : Ctx n Key (Nat ⊕ α))
    (src : Source n Key (Data Leaf)) (σ : Assignment n Key α) (env : Registers n Key Leaf Γ)
    (l : Layout) (c : CoreComp n Key) :=
  let p := protocol tag sig
  let frame := methodFrame sig keys tag (n := n)
  ∃ bs helpers, Agrees δ σ p σ.nominal (extendCtx (slots sig keys) ctx) bs ∧
    PartialEvaluation.Supplies (p.eval σ.outer) bs (install env (slots sig keys)) ∧
    (∀ θ, Agrees δ σ p θ frame.ctx (helpers θ)) ∧
    Typing δ σ (p.eval σ.outer) (support frame) helpers (conversion sig keys src.requires.length)
      (layouts sig keys Γ) bs src l c

/-- One original client and one original implementation per reachable
dictionary. Their evaluations are equal to the code produced by inference
at *all* recursion bounds and in every permitted sharing context. Linking
must succeed even at zero depth. A cut inside a finite approximation
does not assert termination. -/
structure SafePrefix (δ : Decls n Key (Data Leaf)) (sig : Signature Key α) (keys : List Key)
    (tag : Leaf → Inference.Base) (Γ : List Layout) (ctx : Ctx n Key (Nat ⊕ α))
    (src : Source n Key (Data Leaf)) (out : Artifact δ (layouts sig keys Γ) α)
    (σ : Assignment n Key α) (env : Registers n Key Leaf Γ) (c : CoreComp n Key) : Prop where
  typed : Judgment δ sig keys tag Γ ctx src σ env out.client.layout c
  core : ∃ helpers, Core δ sig keys tag Γ ctx src out σ c helpers
  declarations : ∀ i ∈ δ.library.cores, ∃ body, bodyOf δ i = some body ∧
    Nonempty (NativeGroups sig δ.core (extend δ i.constraints []) body (layoutOf δ i.role))
  methods : ∀ g, Reachable δ σ src.requires g → Method δ sig tag out σ g
  client : ∃ t : NativeGroups sig δ.core (extend δ src.requires Γ) src.body out.client.layout,
    ∀ other k, let table := instantiate δ σ (other ++ out.requires) out.methods k
      ∃ args, supply δ table σ.nominal env src.requires = some args ∧
        runShared δ (layouts sig keys Γ) out σ (install env (slots sig keys)) other k =
          some (t.eval k args) ∧
        ∀ depth, Observe tag sig σ.outer c depth (t.eval k args)

/-- Inhabitance at a specified assignment, layout and type is exact.
If compilation fails or there is no such instance, the right side is
impossible. This does not rely on adequacy of an external solver. -/
theorem exact_iff {l} (valid : ValidDecls δ)
    (inputs : QualifiedExecution.EnvRel δ (protocol tag sig) Γ ctx σ env) :
    (∃ out, compile sig keys tag δ Γ ctx src = some out ∧ out.client.layout = l ∧
      QualifiedExecution.Instance δ (scheme δ (layouts sig keys Γ) out) σ c) ↔
      Judgment δ sig keys tag Γ ctx src σ env l c := by
  have supplied := install_valid tag sig σ.outer (slots sig keys)
    (assign δ σ σ.nominal ∘ Sum.inr) rfl inputs
  exact QualifiedJudgment.inferWith_env_iff valid (install env (slots sig keys)) supplied

/-- §6. No stage, source layout proof, valid cache or sharing invariant
is supplied by the caller. In particular the same four hypotheses suffice
for arbitrarily deep resumptions. -/
theorem sound (valid : ValidDecls δ) (ok : compile sig keys tag δ Γ ctx src = some out)
    (typed : QualifiedExecution.Instance δ (scheme δ (layouts sig keys Γ) out) σ c)
    (inputs : QualifiedExecution.EnvRel δ (protocol tag sig) Γ ctx σ env) :
    SafePrefix δ sig keys tag Γ ctx src out σ env c := by
  obtain ⟨helpers, cert⟩ : ∃ helpers, Core δ sig keys tag Γ ctx src out σ c helpers :=
    QualifiedJudgment.soundWith valid ok typed
  obtain ⟨⟨t⟩, decls⟩ := recover_client sig keys tag δ Γ ctx src out ok
  refine ⟨(exact_iff valid inputs).mp ⟨out, ok, rfl, typed⟩, ⟨helpers, cert⟩, decls,
    fun _ r => method cert r, t, ?_⟩
  intro other k
  have runs depth := source_sound sig keys tag δ Γ ctx src out σ c env depth valid ok typed inputs t k
  obtain ⟨args, provided, executed, _⟩ := runs 0
  refine ⟨args, ?_, ((cert.shared other k).1 _).trans executed, ?_⟩
  · refine (supply_congr (Γ := Γ) δ _ _ σ.nominal env src.requires ?_).trans provided
    intro q mem
    exact ((cert.shared other k).2.2 _ (.root q mem)).1
  · intro depth
    obtain ⟨args', supplied, _, obs⟩ := runs depth
    cases Option.some.inj (supplied.symm.trans provided)
    exact obs

end Yulang.UnifiedInference.Assurance
