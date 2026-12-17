import Yulang.WindowArrowImageSafety
import Yulang.WindowArrowAssurance

/-!
# §6 with a concrete execution of external addresses

This is the open version. `Outer` still has its original meaning, so
the inputs may be arbitrary jobs of the declared types. An unsafe
external handle is not evidence for an arrow in that environment.
The closed version in WindowArrowImageClosed builds its own inputs.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Image

open DictionaryParameters (Decls Assignment Reachable Resolved methodType)
open OperationPackets (Protocol)
open InfiniteOperationalCorrespondence (CoreComp)
open QualifiedExecution (Scheme)
open RecursiveExecution (pureType)
open Session (Call)
open Link (Jobs Outer)
open Assurance (Source query calls)

variable {n : Nat} {Key α : Type} [DecidableEq Key]
    {δ : Decls n Key Word} {lib : Library n Key} {p : Protocol Key Word α}
    {src : Source n Key Word α} {left right : List (Call n Key Word α)}
    {published : Scheme n Key α} {σ : Assignment n Key α} {c : CoreComp n Key}
    {env : Jobs n Key Word}

structure Guarantee (δ : Decls n Key Word) (lib : Library n Key) (p : Protocol Key Word α)
    (src : Source n Key Word α) (left right : List (Call n Key Word α))
    (published : Scheme n Key α) (σ : Assignment n Key α) (c : CoreComp n Key)
    (env : Jobs n Key Word) : Prop where
  general : Windows.Guarantee δ (machine lib) p src left right published σ c env
  methods : ∀ g, Reachable δ σ src.requires g → Resolved δ σ g ∧
    ∃ w, Shared.joint δ σ src.methods (Shared.captured src env) (calls src env left right) g =
      some w ∧ SafeState (prepare lib) (p.eval σ.outer) (pureType (methodType δ σ g)) ⟨w,[]⟩
  safe : ∃ first, Shared.run δ σ src env left right = some first ∧
    Link.start δ σ ((query src).code src.methods) (Assurance.captured src env) env =
      some first.read ∧
    (∀ log h, Dialogue (prepare lib) log first h ↔ Reference (machine lib) log first.read h) ∧
    ∀ last, Follows (prepare lib) (p.eval σ.outer) first last →
      SafeState (prepare lib) (p.eval σ.outer) c last ∧
      ∀ d, QualifiedExecution.Instance δ published σ d →
        SafeState (prepare lib) (p.eval σ.outer) d last

theorem implement
    (base : Windows.Guarantee δ (machine lib) p src left right published σ c env) :
    Guarantee δ lib p src left right published σ c env := by
  refine ⟨base,?_,?_⟩
  · intro g reach
    obtain ⟨resolved,w,hit,_,good⟩ := base.methods g reach
    exact ⟨resolved,w,hit,safety good.typed⟩
  · obtain ⟨first,running,_,linked,_,all⟩ := base.safe
    refine ⟨first,running,linked,fun log h => dialogue_iff _ log _ h,?_⟩
    obtain ⟨here,others⟩ := all first .refl
    intro last steps
    exact ⟨safety (steps.project.preserve here.typed),
      fun d use => safety (steps.project.preserve (others d use).typed)⟩

/-- Same four premises as `Windows.sound`, with no hypothesis on the
behavior of a host callback. Recursion is interpreted by the machine. -/
theorem sound {cut : Nat}
    (valid : DictionaryParameters.ValidDecls δ)
    (ok : Assurance.compile δ (machine lib) p src cut (left.map Call.query) (right.map Call.query) =
      some published)
    (typed : QualifiedExecution.Instance δ published σ c)
    (outer : Outer δ σ (machine lib) p σ.nominal (query src).ctx env) :
    Guarantee δ lib p src left right published σ c env :=
  implement (Windows.sound valid ok typed outer)

end Yulang.UnifiedInference.ArrowPackets.Windows.Image
