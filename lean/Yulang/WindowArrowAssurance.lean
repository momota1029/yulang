import Yulang.WindowArrowSafety
import Yulang.WindowArrowLink
import Yulang.WindowArrowDescriptors

/-!
# §6 for the segmented implementation of resolved arrow packets

The static algorithm and the four premises are exactly those of
`ArrowPackets.Assurance.sound`. Both method jobs and clients are built
in the fast representation. Neither the other clients nor the methods
and helpers come with any extra safety premises.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows

open DictionaryParameters (Decls Assignment Reachable Resolved methodType)
open OperationPackets (Protocol)
open InfiniteOperationalCorrespondence (CoreComp)
open QualifiedExecution (Scheme)
open RecursiveExecution (pureType)
open Session (Call)
open Link (Jobs Outer)
open Assurance (Source query calls)

variable {n : Nat} {Key Atom α : Type} [DecidableEq Key]
    {δ : Decls n Key Atom} {M : Machine n Key Atom} {p : Protocol Key Atom α}
    {src : Source n Key Atom α} {left right : List (Call n Key Atom α)}
    {published : Scheme n Key α} {σ : Assignment n Key α} {c : CoreComp n Key}
    {env : Jobs n Key Atom}

/-- Equality at the chosen position of any batch, compared to an
independent link. This direction too includes ill-typed interactions
and ordinary runtime failure. Link failure itself is Shared.failed_iff. -/
theorem Shared.observation_iff (M : Machine n Key Atom)
    (δ : Decls n Key Atom) (σ : Assignment n Key α) (src : Source n Key Atom α)
    (env : Jobs n Key Atom) (left right : List (Call n Key Atom α))
    (log : Transcript n Key Atom) (h : Head n Key Atom) :
    (∃ first, Shared.run δ σ src env left right = some first ∧ Dialogue M log first h) ↔
    (∃ job, Link.start δ σ ((query src).code src.methods) (Assurance.captured src env) env =
      some job ∧ Reference M log job h) := by
  rw [Shared.run_eq, Assurance.run_eq]
  cases Link.start δ σ ((query src).code src.methods) (Assurance.captured src env) env <;>
    simp [start_iff]

structure Guarantee (δ : Decls n Key Atom) (M : Machine n Key Atom) (p : Protocol Key Atom α)
    (src : Source n Key Atom α) (left right : List (Call n Key Atom α))
    (published : Scheme n Key α) (σ : Assignment n Key α) (c : CoreComp n Key)
    (env : Jobs n Key Atom) : Prop where
  original : Assurance.Guarantee δ M p src left right published σ c env
  methods : ∀ g, Reachable δ σ src.requires g → Resolved δ σ g ∧
    ∃ w, Shared.joint δ σ src.methods (Shared.captured src env) (calls src env left right) g =
      some w ∧
      Session.joint δ σ src.methods (Assurance.captured src env) (calls src env left right) g =
        some w.read ∧
      SafeState M (p.eval σ.outer) (pureType (methodType δ σ g)) ⟨w,[]⟩
  safe : ∃ first, Shared.run δ σ src env left right = some first ∧
    Assurance.run δ src σ env left right = some first.read ∧
    Link.start δ σ ((query src).code src.methods) (Assurance.captured src env) env =
      some first.read ∧
    (∀ log h, Dialogue M log first h ↔ Reference M log first.read h) ∧
    ∀ last, Follows M (p.eval σ.outer) first last →
      SafeState M (p.eval σ.outer) c last ∧
      ∀ d, QualifiedExecution.Instance δ published σ d →
        SafeState M (p.eval σ.outer) d last

theorem implement (base : Assurance.Guarantee δ M p src left right published σ c env) :
    Guarantee δ M p src left right published σ c env := by
  refine ⟨base,?_,?_⟩
  · intro g reach
    obtain ⟨resolved,x,hit,typed⟩ := base.methods g reach
    have mem : (⟨query src,env⟩ : Call n Key Atom α) ∈ calls src env left right :=
      List.mem_append_right _ (.head _)
    refine ⟨resolved,load x,?_,?_,?_⟩
    · rw [Shared.captured_eq, Shared.joint_eq δ σ _ _ mem reach, hit]
      rfl
    · rw [read_load, hit]
    · apply safety
      rw [read_fresh, read_load]
      exact typed
  · obtain ⟨job,position,independent,all⟩ := base.safe
    refine ⟨start job,?_,?_,?_,fun log h => dialogue_iff M log _ h,?_⟩
    · rw [Shared.run_eq, position]
      rfl
    · rw [start_eq, position]
    · rw [start_eq, independent]
    · intro last path
      have witness := path.project
      rw [start_eq] at witness
      obtain ⟨here,others⟩ := all _ witness
      exact ⟨safety here,fun d chosen => safety (others d chosen)⟩

/-- Valid declarations, success at this position, one instance of the
published scheme and the original source environment relation suffice.
All subsequent instances hold at the same fast states simultaneously. -/
theorem sound {cut : Nat}
    (valid : DictionaryParameters.ValidDecls δ)
    (ok : Assurance.compile δ M p src cut (left.map Call.query) (right.map Call.query) =
      some published)
    (typed : QualifiedExecution.Instance δ published σ c)
    (outer : Outer δ σ M p σ.nominal (query src).ctx env) :
    Guarantee δ M p src left right published σ c env :=
  implement (Assurance.sound valid ok typed outer)

end Yulang.UnifiedInference.ArrowPackets.Windows
