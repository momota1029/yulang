import Yulang.I143AnchoredInterval689
import Audit.I143C689UnionResume

namespace Yulang.I143.C689.AnchoredIntervalAudit
open Yulang.I143.C687
open FamilyNormalAudit (chain)
open Common (Ty)
open AnchoredInterval

def ambient : Fin 4 → Ty := fun _ => .top
def permitted : List (UpperBound 4) := [(0,.top)]
def fails : List (UpperBound 4) := [(2,.base .bool)]

theorem larger_cap_allows_model :
    ∃ v, Feasible chain [] ambient v ∧ FitsUpper permitted v :=
  (exact_interval chain [] ambient permitted).mpr
    ⟨⟨(FamilyNormal.id_check chain).mp rfl,fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h)⟩,by
      intro x h
      have eq := List.mem_singleton.mp h
      subst x
      exact CommonEffectTypeNormalisation.subtype_top _⟩

theorem cap_applies_through_transitive_alias :
    ¬ ∃ v, Feasible chain [] ambient v ∧ FitsUpper fails v := by
  intro h
  have upper := (exact_interval chain [] ambient fails).mp h
  have small := upper.2 (2,.base .bool) List.mem_cons_self
  change Common.Subtype (BaseUnionOrder.ty [.bool,.int]) (.base .bool) at small
  have intOnly := (BaseUnionOrder.source_union [.bool,.int] _).mp small .int (by decide)
  have overflow := (BaseOrder.base_iff .int .bool).mp intOnly
  contradiction

end Yulang.I143.C689.AnchoredIntervalAudit
#print axioms Yulang.I143.C689.AnchoredInterval.witness_below_every_model
#print axioms Yulang.I143.C689.AnchoredInterval.exact_interval
#print axioms Yulang.I143.C689.AnchoredInterval.local_witness_choice_is_semantic
#print axioms Yulang.I143.C689.AnchoredIntervalAudit.larger_cap_allows_model
#print axioms Yulang.I143.C689.AnchoredIntervalAudit.cap_applies_through_transitive_alias
