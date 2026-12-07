import Yulang.I143PlanPrincipality689
import Audit.I143C689Anchors

namespace Yulang.I143.C689.PlanPrincipalAudit
open Yulang.I143.C687
open Yulang.I143.C688
open Yulang.I143.C689.SymbolicAudit (split A B)
open FamilyBundleAudit (table expression)
open FamilyObligations (Plan)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)

def readyPlan : Plan 2 := .pair (.leaf ⟨⟨⟨2,0⟩,A,A⟩,.send⟩)
  (.leaf ⟨⟨⟨3,1⟩,B,B⟩,.send⟩)

theorem actual_symbolic_pair : FamilyPlanEntry.infer table expression = .symbolic readyPlan := rfl

theorem all_family_types (v : Fin 2 → Common.Ty) (key : SymbolicCenter.Ref 2 → Nat) (out : Computation) :
    CommonEffectRecursiveSource.Typing (FamilyBundle.semantics table v key) [] expression.embed out ↔
    Comp.le Common.model (FamilyObligations.minimum v key readyPlan) out :=
  PlanPrincipality.symbolic_principal table expression readyPlan actual_symbolic_pair v key out

theorem consumed_pair_principal (out : Computation) :
    CommonEffectRecursiveSource.Typing
      (FamilyBundle.semantics split.table (FamilyBundleGround.valuation PlanAudit.bVal) (FamilyBundleGround.key PlanAudit.bVal))
      [] PlanAudit.mixed.embed out ↔ Comp.le Common.model PlanGroundAudit.minimum out :=
  PlanPrincipality.pending_principal_after_value split.table PlanAudit.mixed PlanAudit.pending
    PlanAudit.whole_tree_is_pending PlanAudit.bVal _ PlanAudit.closes_all_at_bool out

end Yulang.I143.C689.PlanPrincipalAudit
#print axioms Yulang.I143.C689.PlanPrincipality.read_complete
#print axioms Yulang.I143.C689.PlanPrincipality.source_uniqueness
#print axioms Yulang.I143.C689.PlanPrincipality.exact_ready
#print axioms Yulang.I143.C689.PlanPrincipality.exact_pending
#print axioms Yulang.I143.C689.PlanPrincipality.symbolic_principal
#print axioms Yulang.I143.C689.PlanPrincipality.pending_principal_after_value
#print axioms Yulang.I143.C689.PlanPrincipalAudit.actual_symbolic_pair
#print axioms Yulang.I143.C689.PlanPrincipalAudit.all_family_types
#print axioms Yulang.I143.C689.PlanPrincipalAudit.consumed_pair_principal
