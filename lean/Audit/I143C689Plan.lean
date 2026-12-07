import Yulang.I143FamilyPlanEntry689
import Audit.I143C689BundleGround

namespace Yulang.I143.C689.PlanAudit
open Yulang.I143.C687
open Yulang.I143.C689.SymbolicAudit (split sites A B)
open Yulang.I143.C689.DiscardAudit (source)
open Yulang.I143.C689.LiteralAudit (literalSource)
open FamilyObligations
open FamilyPlanEntry
open Yulang.I141.C675 (Resolved)
open StructuredKeys (Shape)

def mixed : Resolved 1 := .pair source (.pair literalSource split.ast)
def sameRefs : SymbolicResidual.Alias 2 := ⟨sites,A,B⟩
def pending := Plan.pair (.leaf ⟨sameRefs,.discard⟩)
  (.pair (.leaf ⟨sameRefs,.literal .bool⟩) (.leaf ⟨sameRefs,.send⟩))

def bVal : Fin 2 → Shape := fun _ => .atom .bool
def iVal : Fin 2 → Shape := fun _ => .atom .int
def separated : Fin 2 → Shape := fun i => if i = 0 then .atom .int else .atom .bool

theorem whole_tree_is_pending : infer split.table mixed = .pending mixed pending := rfl

theorem closes_all_at_bool :
    consume (infer split.table mixed) bVal =
      some (minimum (FamilyBundleGround.valuation bVal) (FamilyBundleGround.key bVal) pending) := rfl

theorem no_partial_return :
    consume (infer split.table mixed) iVal = none ∧
    consume (infer split.table mixed) separated = none := ⟨rfl,rfl⟩

theorem closed_tree_has_independent_typing :
    CommonEffectRecursiveSource.Typing
      (FamilyBundle.semantics split.table (FamilyBundleGround.valuation bVal) (FamilyBundleGround.key bVal))
      [] mixed.embed (minimum (FamilyBundleGround.valuation bVal) (FamilyBundleGround.key bVal) pending) :=
  consumed_typed split.table mixed pending whole_tree_is_pending bVal _ closes_all_at_bool

end Yulang.I143.C689.PlanAudit
#print axioms Yulang.I143.C689.FamilyObligations.code_exact
#print axioms Yulang.I143.C689.FamilyObligations.leaf_exact
#print axioms Yulang.I143.C689.FamilyObligations.raw_typing
#print axioms Yulang.I143.C689.FamilyPlanEntry.static_exact
#print axioms Yulang.I143.C689.FamilyPlanEntry.ground_exact
#print axioms Yulang.I143.C689.FamilyPlanEntry.infer_ready
#print axioms Yulang.I143.C689.FamilyPlanEntry.infer_pending
#print axioms Yulang.I143.C689.FamilyPlanEntry.pending_exact_at_ground
#print axioms Yulang.I143.C689.FamilyPlanEntry.consumed_typed
#print axioms Yulang.I143.C689.PlanAudit.whole_tree_is_pending
#print axioms Yulang.I143.C689.PlanAudit.closes_all_at_bool
#print axioms Yulang.I143.C689.PlanAudit.no_partial_return
#print axioms Yulang.I143.C689.PlanAudit.closed_tree_has_independent_typing
