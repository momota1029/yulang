import Yulang.ProductOperations
import Yulang.SharedDictionaries

/-! Recover the converters from the environment actually used by the
dictionary linker. A caller does not supply the two evaluation equalities
needed by dispatch_exact. -/
namespace Yulang.UnifiedInference.QualifiedExecution.ProductPackets

open DictionaryParameters
open FieldInference (Layout Local shapes localAt Emits elaborate)
open OperationalTyping (Env Expr)
open PartialEvaluation (Result thenDo)
open InfiniteOperationalCorrespondence (CoreComp)

variable {n : Nat} {Key Leaf α : Type} {Γ : List Layout}

def Found (env : Env (Result n Key (Data Leaf)) (shapes Γ)) (i : Nat) (a : Adapter α) :=
  ∃ ref : Local Γ i a.layoutOf, localAt Γ i = some ⟨_, ref⟩ ∧ env ref.index = a.code

private theorem Found.cons {env : Env (Result n Key (Data Leaf)) (shapes Γ)}
    {i : Nat} {a : Adapter α} (h : Found env i a)
    {l : Layout} (x : Result n Key (Data Leaf) l.shape) :
    Found (Γ := l :: Γ) (Env.cons x env) (i + 1) a := by
  obtain ⟨ref, found, value⟩ := h
  exact ⟨.there ref, by rw [localAt, found]; rfl, value⟩

theorem installed (env : Env (Result n Key (Data Leaf)) (shapes Γ))
    (as : List (Adapter α)) (i : Nat) (a : Adapter α) (hit : as[i]? = some a) :
    Found (Γ := as.map Adapter.layoutOf ++ Γ) (install env as) i a := by
  induction as generalizing i with
  | nil => simp at hit
  | cons b bs ih =>
    cases i with
    | zero =>
      cases Option.some.inj hit
      exact ⟨.here, rfl, rfl⟩
    | succ i => exact (ih i hit).cons (l := b.layoutOf) b.code

variable (sig : Signature Key α) (keys : List Key)

def Installed (base : Nat) (env : Env (Result n Key (Data Leaf)) (shapes Γ)) :=
  ∀ i a, (slots sig keys)[i]? = some a → Found env (base + i) a

theorem push {base : Nat} {env : Env (Result n Key (Data Leaf)) (shapes Γ)}
    (ports : Installed sig keys base env) (l : Layout) (v : Result n Key (Data Leaf) l.shape) :
    Installed sig keys (Γ := l :: Γ) (base + 1) (Env.cons v env) := by
  intro i a h
  rw [show base + 1 + i = base + i + 1 by omega]
  exact (ports i a h).cons (l := l) v

theorem supplied (δ : Decls n Key (Data Leaf)) (cache : Cache δ) (θ : Roles.Subst)
    (env : Env (Result n Key (Data Leaf)) (shapes Γ)) (qs : List Roles.Goal)
    (actual : Env (Result n Key (Data Leaf)) (shapes (extend δ qs (layouts sig keys Γ))))
    (linked : supply δ cache θ (install env (slots sig keys)) qs = some actual) :
    Installed sig keys qs.length actual := by
  induction qs with
  | nil =>
    cases Option.some.inj linked
    intro i a hit
    rw [List.length_nil, Nat.zero_add]
    exact installed env _ i a hit
  | cons q rest ih =>
    rw [supply] at linked
    obtain ⟨v, _, more⟩ := Option.bind_eq_some_iff.mp linked
    obtain ⟨tail, ok, eq⟩ := Option.bind_eq_some_iff.mp more
    cases Option.some.inj eq
    exact push sig keys (ih tail ok) (layoutOf δ q.role) v

variable [DecidableEq Key]

/-- For a successfully lowered request with a compiled argument, the
elaborator produces code whose entire computation tree agrees with
direct dispatch. Both converter lookups follow from the environment. -/
theorem dispatch (d : FieldInference.Decls n Key (Data Leaf))
    (env : Env (Result n Key (Data Leaf)) (shapes Γ)) (s : Scope)
    (ports : Installed sig keys s.start env) (k : Key)
    (src arg translated : SourceTerm n Key Leaf)
    (lowered : lower sig keys s (.request k src) = some translated)
    (input : lower sig keys s src = some arg)
    (x : Expr n Key (Data Leaf) (shapes Γ) (layout (sig.argument k)).shape)
    (built : Emits d Γ arg (layout (sig.argument k)) x)
    (compiled : elaborate d Γ arg = some ⟨_,x,built⟩) :
    ∃ code, ∃ (deriv : Emits d Γ translated (layout (sig.reply k)) code),
      elaborate d Γ translated = some ⟨_,code,deriv⟩ ∧
      PartialEvaluation.run env code = thenDo (PartialEvaluation.run env x) (fun v =>
        .request (Directed.raw k) (pack (sig.argument k) v)
          (fun reply => .pure (unpack (sig.reply k) reply))) := by
  rw [lower] at lowered
  obtain ⟨i,hit,more⟩ := Option.bind_eq_some_iff.mp lowered
  rw [input] at more
  cases Option.some.inj more
  have four := selected sig keys k i hit
  have send := congrArg (fun xs => xs[0]?) four
  have recv := congrArg (fun xs => xs[2]?) four
  simp [List.getElem?_drop, ProductPackets.ports] at send recv
  obtain ⟨t,readSend,hs⟩ := ports i _ send
  have reply := ports (i + 2) _ recv
  rw [← Nat.add_assoc] at reply
  obtain ⟨r,readRecv,hr⟩ := reply
  refine ⟨_, .app (.var r) (.request (.app (.var t) built)), ?_,
    dispatch_exact k _ _ env (.var t.index) (.var r.index) x hs hr⟩
  simp only [elaborate, readRecv, readSend, compiled, Option.map_some,
    bind, Option.bind, Adapter.layoutOf, ↓reduceDIte]
  rfl

variable (tag : Leaf → Inference.Base) (δ : Decls n Key (Data Leaf)) (Γ : List Layout)
  (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α)) (src : Source n Key (Data Leaf))
  (out : Artifact δ (layouts sig keys Γ) α) (σ : Assignment n Key α)
  (c : CoreComp n Key) (env : Env (Result n Key (Data Leaf)) (shapes Γ))

theorem client_ports (valid : ValidDecls δ) (ok : compile sig keys tag δ Γ ctx src = some out)
    (typed : Instance δ (scheme δ (layouts sig keys Γ) out) σ c)
    (inputs : EnvRel δ (protocol tag sig) Γ ctx σ env) (fuel : Nat) :
    ∃ args, supply δ (instantiate δ σ out.requires out.methods fuel) σ.nominal
        (install env (slots sig keys)) out.requires = some args ∧
      Installed sig keys out.requires.length args := by
  obtain ⟨x,h,_⟩ := (sound sig keys tag δ Γ ctx src out σ c env 0 valid ok typed inputs).1 fuel
  unfold execute QualifiedExecution.run at h
  obtain ⟨args,linked,_⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨args,linked,supplied sig keys δ _ _ env _ args linked⟩

/-- Identify the actual execution behind each reachable cache entry.
Its port positions depend on the selected impl's prerequisites. -/
theorem linked_ports (valid : ValidDecls δ) (ok : compile sig keys tag δ Γ ctx src = some out)
    (typed : Instance δ (scheme δ (layouts sig keys Γ) out) σ c)
    (inputs : EnvRel δ (protocol tag sig) Γ ctx σ env)
    (fuel : Nat) (g : Roles.Goal) (reach : Reachable δ σ src.requires g) :
    let cache := instantiate δ σ out.requires out.methods fuel
    ∃ i, Roles.candidates (scope δ σ).cores g = [i] ∧
      ∃ (body : RecursiveExecution.Artifact n Key (Data Leaf)
           (extend δ i.constraints (layouts sig keys [])) (Slots α)),
        out.methods i = some ⟨layouts sig keys [], install Env.nil (slots sig keys), body⟩ ∧
        ∃ args, supply δ cache (premises i g) (install (Γ := []) Env.nil (slots sig keys))
            i.constraints = some args ∧
          Installed sig keys i.constraints.length args ∧
          ∃ eq : body.layout = layoutOf δ g.role,
            cache g = some (cast (congrArg (fun l : Layout => Result n Key (Data Leaf) l.shape) eq)
              (RecursiveExecution.run fuel args body.code)) := by
  obtain ⟨_,_,ready,_,resolved,_⟩ := integrated sig keys tag δ Γ ctx src out σ c env 0
    valid ok typed inputs
  obtain ⟨_,_,_,i,sel,_⟩ := resolved g reach
  have cand : i ∈ Roles.candidates (scope δ σ).cores g := by rw [sel]; exact .head _
  have mem := available δ σ (Roles.mem_candidates.mp cand).1
  unfold compile inferWith at ok
  obtain ⟨cat,prep,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨client,_,eq⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj eq
  obtain ⟨_,body,lookup,_,_,_⟩ := preparedUsing δ (protocol tag sig)
    (methodFrame sig keys tag) prep i mem
  obtain ⟨v,hit,_⟩ := ready fuel g reach
  let cache := instantiate δ σ src.requires cat fuel
  change cache g = some v at hit
  have ev : evaluate δ σ cat fuel cache g = some v :=
    (instantiate_unfold δ σ cat fuel src.requires g reach).symm.trans hit
  unfold evaluate at ev
  rw [sel] at ev
  simp only [lookup] at ev
  split at ev
  · rename_i same
    obtain ⟨args,linked,result⟩ := Option.map_eq_some_iff.mp ev
    exact ⟨i,sel,body,lookup,args,linked,
      supplied sig keys δ cache _ (Γ := []) Env.nil i.constraints args linked,
      same,hit.trans (congrArg some result.symm)⟩
  · contradiction

end Yulang.UnifiedInference.QualifiedExecution.ProductPackets
