import Yulang.ProductRecovery
import Yulang.QualifiedJudgmentExecution

/-! A cache entry is the evaluation of its source, before installing
product adapters. The same derivation works for every client, set of
additional roots, unfolding bound, and observation depth. -/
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

abbrev Core (δ : Decls n Key (Data Leaf)) (sig : Signature Key α) (keys : List Key)
    (tag : Leaf → Inference.Base) (Γ : List Layout) (ctx : Ctx n Key (Nat ⊕ α))
    (src : Source n Key (Data Leaf)) (out : Artifact δ (layouts sig keys Γ) α)
    (σ : Assignment n Key α) (c : CoreComp n Key) :=
  Guarantee δ (protocol tag sig) (methodFrame sig keys tag) (conversion sig keys src.requires.length)
    (layouts sig keys Γ) (extendCtx (slots sig keys) ctx) src out σ c

/-- Supply the original implementation using the actual shared table.
No method interpretation, externally chosen bodies, or layout witnesses
are needed in addition to a successful inference and instance. -/
def Method (δ : Decls n Key (Data Leaf)) (sig : Signature Key α) (tag : Leaf → Inference.Base)
    {Δ : List Layout} (out : Artifact δ Δ α) (σ : Assignment n Key α) (g : Roles.Goal) :=
  ∃ i, Roles.candidates (scope δ σ).cores g = [i] ∧
    ∃ body, bodyOf δ i = some body ∧
      ∃ source : NativeGroups sig δ.core (extend δ i.constraints []) body (layoutOf δ g.role),
        ∀ other k, let table := instantiate δ σ (other ++ out.requires) out.methods k
          ∃ args, supply δ table (premises i g) (Γ := []) Env.nil i.constraints = some args ∧
            table g = some (source.eval k args) ∧
            ∀ depth, Observe tag sig σ.outer (RecursiveExecution.pureType (methodType δ σ g))
              depth (source.eval k args)

/-- The proof uses the actual selected implementation from the
independent judgment. Recover the source layout once, then relate the
prerequisites before and after sharing. -/
theorem method {helpers} (cert : Core δ sig keys tag Γ ctx src out σ c helpers)
    {g} (reach : Reachable δ σ src.requires g) : Method δ sig tag out σ g := by
  obtain ⟨i, hit, body, ⟨l, e, sch⟩, lookup, _, checked, _, same, run⟩ :=
    cert.implementation reach
  change l = layoutOf δ g.role at same
  subst l
  obtain ⟨t⟩ := recover_groups (sig := sig) (keys := keys) (Γ := extend δ i.constraints [])
    (dictionaries := i.constraints.length) (depth := 0)
    (by rw [Nat.zero_add]; exact Mirrors.dictionaries sig keys δ i.constraints [])
    (QualifiedExecution.CheckedGroups.groupsUsing _ _ checked)
  refine ⟨i, hit, body, lookup, t, ?_⟩
  intro other k
  let own := instantiate δ σ out.requires out.methods k
  let table := instantiate δ σ (other ++ out.requires) out.methods k
  have agrees (q) (r : Reachable δ σ src.requires q) : table q = own q :=
    ((cert.shared other k).2.2 q r).1
  obtain ⟨target, linked, stored, safe⟩ := run k
  obtain ⟨args, supplied, matched⟩ :=
    supply_corresponds sig keys δ own (premises i g) (Γ := []) Env.nil i.constraints target linked
  have corr : Corresponds sig keys (initial (0 + i.constraints.length) (slots sig keys).length)
      args target := by rw [Nat.zero_add]; exact matched
  have equal := groups_correct t corr checked k
  refine ⟨args, ?_, (agrees g reach).trans (stored.trans (congrArg some equal)), ?_⟩
  · refine (supply_congr (Γ := []) δ table own (premises i g) Env.nil i.constraints ?_).trans supplied
    intro q mem
    apply agrees
    apply Reachable.child reach
    unfold children
    rw [hit]
    exact List.mem_map_of_mem mem
  · intro depth
    rw [← equal]
    exact (observe_iff tag sig σ.outer _ _ _).mpr (safe depth)

end Yulang.UnifiedInference.Assurance
