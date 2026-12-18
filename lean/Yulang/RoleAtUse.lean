import Yulang.ClosedReceivers
import Yulang.ReceiverIndex
import Yulang.MethodResolution

/-! Move a role request before the receiver probe. These results require
independent evidence for excluding higher-priority members. The results
do not infer an implementation from the result of its own method. -/
namespace Yulang.UnifiedInference.QualifiedExecution.RoleAtUse
open Receivers Roles
open MethodResolution (Reference Scope UniqueRole unknown unknown_role_iff)

/-- Once the receiver is closed, substitution in the rest of the
component cannot change the list of matching unary implementations.
This includes missing and overlapping entries. -/
theorem closed (nodes : List Node) {t : Table} (built : build nodes = some t)
    (c : Cell) (member : c ∈ t) (fixed : c.closed = true)
    (xs : List Impl) (role : Nat) (σ : Subst) :
    ReceiverIndex.lookup (ReceiverIndex.compile xs) ⟨role, [c.term]⟩ =
      Roles.candidates xs ((Goal.mk role [c.term]).subst σ) := by
  rw [ReceiverIndex.exact_candidates]
  simp only [Goal.subst, substArgs, build_valid nodes built c member fixed σ]

/-- A higher-priority field or inherent method, if present, wins.
For a uniform group of sites the individual inputs are kept distinct. -/
def requests {α : Type} (scope : Scope) (name : Nat)
    (prior : α → Option Reference) (sites : List α) :=
  sites.map fun site =>
    (site, match prior site with
           | some ref => Methods.Selection.unique ref
           | none => unknown scope name)

theorem uniform {α : Type} (scope : Scope) (name role decl : Nat)
    (unique : UniqueRole scope name role decl)
    (prior : α → Option Reference) (sites : List α)
    (clear : ∀ site ∈ sites, prior site = none) :
    requests scope name prior sites =
      sites.map (fun site => (site, Methods.Selection.unique (Reference.role role decl))) := by
  apply List.map_congr_left
  intro site mem
  simp only [clear site mem, (unknown_role_iff scope name role decl).mpr unique]

end Yulang.UnifiedInference.QualifiedExecution.RoleAtUse
