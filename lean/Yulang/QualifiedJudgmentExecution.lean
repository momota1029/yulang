import Yulang.QualifiedJudgment
import Yulang.SharedDictionaries

/-! The qualified scheme and the independent source judgment give the
same guarantees for all callers. In particular a reachable dictionary
has a typed source, a cache entry, and a successful evaluation of the
selected implementation against the very same cache. -/
namespace Yulang.UnifiedInference.QualifiedJudgment

open DictionaryParameters
open FieldInference (Layout)
open QualifiedExecution (Source inferWith scheme)
open RecursiveExecution (Ctx Stage)
open OperationPackets (Protocol)
open InfiniteOperationalCorrespondence (CoreComp)

variable {n : Nat} {Key Atom α : Type} [DecidableEq Key]

/-- Every unfolding budget uses the actual method table. Even if the
outer context has no inhabitants, the dictionary conclusions hold. -/
structure Guarantee (δ : Decls n Key Atom) (p : Protocol Key Atom α)
    (frame : MethodFrame n p) (stage : Stage n Key Atom) (Γ : List Layout)
    (ctx : Ctx n Key (Nat ⊕ α)) (src : Source n Key Atom)
    (out : QualifiedExecution.Artifact δ Γ α) (σ : Assignment n Key α)
    (c : CoreComp n Key) (helpers : Captures n Key) : Prop where
  requires : out.requires = src.requires
  prepared : prepareUsing δ p frame δ.library.cores = some out.methods
  linked : RecursiveExecution.LinkedDecls δ.core
  captures : ∀ θ, Agrees δ σ p θ frame.ctx (helpers θ)
  methods : Methods δ σ (p.eval σ.outer) (support frame) helpers src.requires
  cache : ∀ k g, Reachable δ σ src.requires g →
    let table := instantiate δ σ out.requires out.methods k
    Ready δ σ p table g ∧ table g = evaluate δ σ out.methods k table g
  client : ∀ bs, Agrees δ σ p σ.nominal ctx bs →
    Typing δ σ (p.eval σ.outer) (support frame) helpers stage Γ bs src out.client.layout c
  safe : ∀ env, QualifiedExecution.EnvRel δ p Γ ctx σ env →
    ∀ depth, QualifiedExecution.SafePrefix δ p Γ out σ c env depth

variable {δ : Decls n Key Atom} {σ : Assignment n Key α} {p : Protocol Key Atom α}
variable {Γ : List Layout} {bs : Bindings n Key} {ctx : Ctx n Key (Nat ⊕ α)}
variable {frame : MethodFrame n p} {helpers : Captures n Key} {stage : Stage n Key Atom}
variable {src : Source n Key Atom} {out : QualifiedExecution.Artifact δ Γ α}
variable {layout : Layout} {c : CoreComp n Key}

omit [DecidableEq Key] in
private theorem linked_decls (valid : ValidDecls δ) : RecursiveExecution.LinkedDecls δ.core := by
  intro id h found
  obtain ⟨g, ref, hit⟩ := Option.bind_eq_some_iff.mp found
  let roles := CompanionInference.roles δ.core
  obtain ⟨ty, selected, signature, _, unique⟩ := MethodInference.associated_layout roles valid.1 g h hit
  exact ⟨g, ty, ref, (MethodInference.dispatch_evidence roles g h hit).2, selected, signature, unique⟩

private theorem guarantee_at (valid : ValidDecls δ)
    (ok : inferWith δ p Γ ctx src frame stage = some out)
    (typed : QualifiedExecution.Instance δ (scheme δ Γ out) σ c)
    (agree : ∀ θ, Agrees δ σ p θ frame.ctx (helpers θ)) :
    Guarantee δ p frame stage Γ ctx src out σ c helpers := by
  have safe env inputs depth :=
    (QualifiedExecution.soundWith δ p Γ ctx src out σ c env frame stage depth valid ok typed inputs).1
  have client bs (related : Agrees δ σ p σ.nominal ctx bs) :=
    (inferWith_iff_at valid related agree).mp ⟨out, ok, rfl, typed⟩
  unfold inferWith at ok
  obtain ⟨cat, ready, next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨compiled, _, eq⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj eq
  have clauses : ∀ g, Reachable δ σ src.requires g → Clause δ σ (schemas δ cat) g := typed.1
  refine ⟨rfl, ready, linked_decls valid, agree, (methods_iff valid ready agree).mp clauses,
    ?_, client, safe⟩
  intro k g reach
  exact ⟨(linkedUsing δ σ p frame ready valid clauses k g reach).1,
    instantiate_unfold δ σ cat k src.requires g reach⟩

/-- No additional premise about the method implementations, static
bindings or runtime environment is needed at a use of the scheme. -/
theorem soundWith (valid : ValidDecls δ)
    (ok : inferWith δ p Γ ctx src frame stage = some out)
    (typed : QualifiedExecution.Instance δ (scheme δ Γ out) σ c) :
    ∃ helpers, Guarantee δ p frame stage Γ ctx src out σ c helpers := by
  obtain ⟨helpers, agree⟩ := captures_exist δ σ frame
  exact ⟨helpers, guarantee_at valid ok typed agree⟩

/-- A source derivation produces the artifact, its instance and all
execution guarantees, with the same static interpretation of helpers. -/
theorem Typing.sound (valid : ValidDecls δ)
    (related : Agrees δ σ p σ.nominal ctx bs)
    (agree : ∀ θ, Agrees δ σ p θ frame.ctx (helpers θ))
    (derivation : Typing δ σ (p.eval σ.outer) (support frame) helpers stage Γ bs src layout c) :
    ∃ out, inferWith δ p Γ ctx src frame stage = some out ∧ out.client.layout = layout ∧
      QualifiedExecution.Instance δ (scheme δ Γ out) σ c ∧
      Guarantee δ p frame stage Γ ctx src out σ c helpers := by
  obtain ⟨out, ok, same, typed⟩ := (inferWith_iff_at valid related agree).mpr derivation
  exact ⟨out, ok, same, typed, guarantee_at valid ok typed agree⟩

/-- At each runtime environment the static relation required by
`Guarantee.client` is already witnessed by the input relation. -/
theorem Guarantee.at_env (h : Guarantee δ p frame stage Γ ctx src out σ c helpers)
    (env) (inputs : QualifiedExecution.EnvRel δ p Γ ctx σ env) :
    (∃ bs, Agrees δ σ p σ.nominal ctx bs ∧ PartialEvaluation.Supplies (p.eval σ.outer) bs env ∧
      Typing δ σ (p.eval σ.outer) (support frame) helpers stage Γ bs src out.client.layout c) ∧
    ∀ depth, QualifiedExecution.SafePrefix δ p Γ out σ c env depth := by
  have safe := h.safe env inputs
  obtain ⟨bs, related, supplied⟩ := inputs
  exact ⟨⟨bs, related, supplied, h.client bs related⟩, safe⟩

/-- Exactness in the original caller context. Even when inference fails,
there is no extra agreement hypothesis on either set of hidden slots. -/
theorem inferWith_env_iff (valid : ValidDecls δ) (env)
    (inputs : QualifiedExecution.EnvRel δ p Γ ctx σ env) :
    (∃ out, inferWith δ p Γ ctx src frame stage = some out ∧ out.client.layout = layout ∧
      QualifiedExecution.Instance δ (scheme δ Γ out) σ c) ↔
    ∃ bs helpers, Agrees δ σ p σ.nominal ctx bs ∧ PartialEvaluation.Supplies (p.eval σ.outer) bs env ∧
      (∀ θ, Agrees δ σ p θ frame.ctx (helpers θ)) ∧
      Typing δ σ (p.eval σ.outer) (support frame) helpers stage Γ bs src layout c := by
  constructor
  · intro accepted
    obtain ⟨bs, related, supplied⟩ := inputs
    obtain ⟨helpers, agree, typed⟩ := (inferWith_iff valid related).mp accepted
    exact ⟨bs, helpers, related, supplied, agree, typed⟩
  · rintro ⟨bs, helpers, related, _, agree, typed⟩
    exact (inferWith_iff_at valid related agree).mpr typed

/-- Sharing with any other set of roots preserves the entire result
and the cache value of every reachable implementation, even a nested
requirement. No validity premise is imposed on the additional roots. -/
theorem Guarantee.shared (h : Guarantee δ p frame stage Γ ctx src out σ c helpers)
    (other : List Roles.Goal) (k : Nat) :
    (∀ env, QualifiedExecution.runShared δ Γ out σ env other k =
      QualifiedExecution.run δ Γ out σ env k) ∧
    (∀ env, QualifiedExecution.EnvRel δ p Γ ctx σ env → ∀ depth,
      ∃ x, QualifiedExecution.runShared δ Γ out σ env other k = some x ∧
        RecursiveExecution.Prefix (p.eval σ.outer) c depth x) ∧
    ∀ g, Reachable δ σ src.requires g →
      let shared := instantiate δ σ (other ++ out.requires) out.methods k
      shared g = instantiate δ σ out.requires out.methods k g ∧ Ready δ σ p shared g := by
  refine ⟨fun env => QualifiedExecution.runShared_eq δ Γ out σ env other k, ?_, ?_⟩
  · intro env inputs depth
    rw [QualifiedExecution.runShared_eq]
    exact h.safe env inputs depth k
  · intro g reach
    have own : Reachable δ σ out.requires g := h.requires.symm ▸ reach
    have joined : Reachable δ σ (other ++ out.requires) g := by
      clear reach
      induction own with
      | root q mem => exact .root q (List.mem_append_right _ mem)
      | child _ child ih => exact .child ih child
    have eq := shared_entry δ σ out.methods k _ _ _ joined own
    obtain ⟨v, found, good⟩ := (h.cache k g reach).1
    exact ⟨eq, v, eq.trans found, good⟩

/-- A nested requirement has a single selected source and compiled
implementation for all budgets. Supplying the actual child entries and
running that code yields precisely the value in the table. The cast
only reconciles the implementation layout with the goal's layout. -/
theorem Guarantee.implementation (h : Guarantee δ p frame stage Γ ctx src out σ c helpers)
    {g : Roles.Goal} (reach : Reachable δ σ src.requires g) :
    ∃ i, Roles.candidates (scope δ σ).cores g = [i] ∧
    ∃ body compiled, bodyOf δ i = some body ∧
      out.methods i = some ⟨frame.layouts, frame.env, compiled⟩ ∧
      RecursiveExecution.inferUsing (frame.convert i.constraints.length) 0 δ.core
        (liftProtocol p) (extend δ i.constraints frame.layouts) (context i.constraints frame.ctx)
        body = some compiled ∧
      RecursiveJudgment.Typing (frame.convert i.constraints.length) 0 δ.core (p.eval σ.outer)
        (extend δ i.constraints frame.layouts)
        (arguments δ σ (premises i g) i.constraints (helpers (premises i g)))
        body (layoutOf δ i.role) (RecursiveExecution.pureType (methodType δ σ g)) ∧
      ∃ eq : compiled.layout = layoutOf δ g.role,
        ∀ k, let table := instantiate δ σ out.requires out.methods k
        ∃ args, supply δ table (premises i g) frame.env i.constraints = some args ∧
          let value := cast (congrArg (fun l : Layout => PartialEvaluation.Result n Key Atom l.shape) eq)
            (RecursiveExecution.run k args compiled.code)
          table g = some value ∧ ∀ depth, RecursiveExecution.Prefix (p.eval σ.outer)
            (RecursiveExecution.pureType (methodType δ σ g)) depth value := by
  obtain ⟨⟨_, _, _, i, selected, _⟩, bodies⟩ := h.methods g reach
  have mem : i ∈ Roles.candidates (scope δ σ).cores g := selected ▸ List.mem_singleton_self i
  obtain ⟨visible, hit⟩ := Roles.mem_candidates.mp mem
  obtain ⟨body, compiled, entry, found, checked, layout⟩ :=
    preparedUsing δ p frame h.prepared i (available δ σ visible)
  obtain ⟨other, same, typed⟩ := bodies i visible hit
  cases Option.some.inj (found.symm.trans same)
  have eq := layout.trans (congrArg (layoutOf δ) hit.1)
  refine ⟨i, selected, body, compiled, found, entry, checked, typed, eq, ?_⟩
  intro k
  obtain ⟨⟨v, stored, good⟩, evaluated⟩ := h.cache k g reach
  unfold evaluate at evaluated
  rw [selected] at evaluated
  simp only [entry, dite_eq_left eq] at evaluated
  obtain ⟨args, supplied, rfl⟩ := Option.map_eq_some_iff.mp (evaluated.symm.trans stored)
  exact ⟨args, supplied, stored, fun depth => RecursiveExecution.prefix_of_valid _ depth _ good⟩

end Yulang.UnifiedInference.QualifiedJudgment
