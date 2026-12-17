import Yulang.ArrowLowering
import Yulang.ArrowLink
import Yulang.QualifiedOptimization

/-!
§6 with operation arguments and responses interpreted as objects.
`compiled` gives both the original qualified guarantee and execution on
the object machine for the *same* artifact and public scheme. Source
placement, nominal head resolution, associated results, rows and the
recursive group constraints are unchanged.

The two machines have different value representations. Here a helper
environment is quantified over typed jobs, independently of the original
layout-indexed environment. There is no assumption supplying dictionary
entries. The bare frame needs no helpers. This is a type safety result,
not a simulation of the two machines or a claim that the layout language
can express every object term.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Qualified

open DictionaryParameters
open FieldInference (Layout)
open InfiniteOperationalCorrespondence (CoreComp)
open QualifiedExecution (Artifact Source scheme inferWith)
open QualifiedJudgment (context_agrees)
open RecursiveExecution (Ctx Stage)
open OperationPackets (Protocol)
open Link (Jobs Code Outer Ready Runs)
open Lowering (Literals program)

variable {n : Nat} {Key Atom α : Type}
    {δ : Decls n Key Atom} {σ : Assignment n Key α} {p : Protocol Key Atom α}
    {Γ : List Layout} {ctx : Ctx n Key (Nat ⊕ α)} {stage : Stage n Key Atom}
    {frame : MethodFrame n p} {src : Source n Key Atom}
    {out : Artifact δ Γ α} {c : CoreComp n Key} {M : Machine n Key Atom}

/-- Only code from the inferred artifact is run. -/
def executable {describe : Atom → OperationPackets.Packet} (l : Literals M describe)
    (out : Artifact δ Γ α) : Code n Key Atom where
  requires := out.requires
  methods i := (out.methods i).map fun method => program l method.body.code
  client := program l out.client.code

variable [DecidableEq Key]

/-- The same support must work at every required instantiation. The linker
adds child dictionaries separately and never appends client inputs. -/
def Helpers (δ : Decls n Key Atom) (σ : Assignment n Key α) (M : Machine n Key Atom)
    (p : Protocol Key Atom α) (frame : MethodFrame n p) (helpers : Jobs n Key Atom) :=
  ∀ θ, Outer δ σ M p θ frame.ctx helpers

theorem bare_helpers : Helpers δ σ M p bare [] := by
  intro θ
  exact ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, by intro _ _ _ h; simp at h⟩

private theorem methods (l : Literals M p.describe)
    (prepared : prepareUsing δ p frame δ.library.cores = some out.methods)
    (resolved : ∀ g, Reachable δ σ out.requires g → Resolved δ σ g)
    (typed : QualifiedExecution.Instance δ (scheme δ Γ out) σ c)
    {helpers : Jobs n Key Atom} (given : Helpers δ σ M p frame helpers) :
    Link.Methods δ σ (executable l out).methods helpers M (p.eval σ.outer) out.requires := by
  intro g reach
  obtain ⟨_,_,_,i,chosen,_⟩ := resolved g reach
  have mem : i ∈ Roles.candidates (scope δ σ).cores g := chosen ▸ List.mem_singleton_self i
  obtain ⟨visible,hit⟩ := Roles.mem_candidates.mp mem
  obtain ⟨decl,_,_,unique,_,_,formula,found,instanceAt⟩ := typed.1 g reach
  cases unique i visible hit
  obtain ⟨body,method,lookup,_,checked,_⟩ :=
    preparedUsing δ p frame prepared _ (available δ σ visible)
  simp only [scheme,schemas,lookup,Option.map_some,Option.some.injEq] at found
  subst formula
  obtain ⟨bs,related,provided⟩ := given (premises decl.impl g)
  refine ⟨_,chosen,program l method.code,bs,by simp [executable,lookup],provided,?_⟩
  intro env inputs k
  have safe := Lowering.safe (p := liftProtocol p) l checked instanceAt
    (context_agrees related decl.impl.constraints) (env := env) (k := k)
  rw [protocol_eq] at safe
  exact safe (inputs k)

structure Execution (δ : Decls n Key Atom) (σ : Assignment n Key α)
    (M : Machine n Key Atom) (p : Protocol Key Atom α) (frame : MethodFrame n p)
    (ctx : Ctx n Key (Nat ⊕ α)) (src : Code n Key Atom) (c : CoreComp n Key) : Prop where
  cache : ∀ helpers, Helpers δ σ M p frame helpers →
    ∀ g, Reachable δ σ src.requires g →
      Ready δ σ M (p.eval σ.outer) (Link.table δ σ src.methods helpers src.requires) g
  safe : ∀ helpers, Helpers δ σ M p frame helpers →
    ∀ env, Outer δ σ M p σ.nominal ctx env →
      Runs M (p.eval σ.outer) c (Link.start δ σ src helpers env)

/-- All clients and response paths, using exactly the catalog whose
source bodies are justified by `QualifiedJudgment.Guarantee`. -/
theorem soundWith (l : Literals M p.describe)
    (valid : ValidDecls δ) (ok : inferWith δ p Γ ctx src frame stage = some out)
    (typed : QualifiedExecution.Instance δ (scheme δ Γ out) σ c) :
    (∃ captures, QualifiedJudgment.Guarantee δ p frame stage Γ ctx src out σ c captures) ∧
    Execution δ σ M p frame ctx (executable l out) c := by
  have original := QualifiedJudgment.soundWith valid ok typed
  refine ⟨original, ?_⟩
  obtain ⟨captures,guarantee⟩ := original
  have solved : ∀ g, Reachable δ σ out.requires g → Resolved δ σ g := by
    rw [guarantee.requires]
    exact fun g reach => (guarantee.methods g reach).1
  have linked {helpers} := methods l guarantee.prepared solved typed (helpers := helpers)
  refine ⟨fun helpers given => Link.linked δ σ _ _ _ _ (linked given),?_⟩
  intro helpers given env outer
  obtain ⟨bs,related,supplied⟩ := outer
  apply Link.launch δ σ _ _ (linked given) supplied
  intro actual inputs k
  unfold inferWith at ok
  obtain ⟨cat,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨client,built,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj eq
  have safe := Lowering.safe (p := liftProtocol p) l built typed.2
    (context_agrees related src.requires) (env := actual) (k := k)
  rw [protocol_eq] at safe
  exact safe (inputs k)

theorem compiled (l : Literals M p.describe) {cut : Nat}
    {published : QualifiedExecution.Scheme n Key α}
    (valid : ValidDecls δ)
    (ok : QualifiedOptimization.compile δ p frame cut stage Γ ctx src = some (out,published))
    (typed : QualifiedExecution.Instance δ published σ c) :
    (∃ captures, QualifiedJudgment.Guarantee δ p frame stage Γ ctx src out σ c captures) ∧
    Execution δ σ M p frame ctx (executable l out) c := by
  rw [QualifiedOptimization.compile_eq] at ok
  obtain ⟨result,built,eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  exact soundWith l valid built ((QualifiedSession.instance_iff cut _ _ _ _).mp typed)

end Yulang.UnifiedInference.ArrowPackets.Qualified
