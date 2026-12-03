import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Actual599

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2.IntervalActual599

open SurfaceA2Goal594 SurfaceA2Goal594.Actual
open S2 S2.Actual599

def reversedActualIntervals : Prefix := {keepObserved with edges := keepObserved.edges.reverse}

/-- A real recursive call shows why an iff on membership does not
certify the interval wire. Addresses and all unrelated fields are
unchanged in this control. -/
theorem authentic_recursive_interval_reordering_preserves_membership_but_is_forbidden :
    (∀ e, e ∈ reversedActualIntervals.edges ↔ BaseInterval keepsRec 11 keepCall e) ∧
    reversedActualIntervals.eqAddresses = keepObserved.eqAddresses ∧
    reversedActualIntervals.edgeAddresses = keepObserved.edgeAddresses ∧
    reversedActualIntervals.preSteps = [] ∧
    auditOriginalPrefix keepText.toByteArray 11 reversedActualIntervals = .differsAt .intervalEdges ∧
    checkPrefix keepText.toByteArray 11 reversedActualIntervals = false := by
  have auth := actual_recursive_sources_satisfy_every_frozen_premise.1
  have witness := reference_fixture_is_verified_without_a_selection_premise
    auth (s:=keepAnchor) (r:=keepObserved) rfl rfl rfl
  have reference : keepObserved = writtenPrefixRecord keepsRec 11 keepCall keepAnchor := rfl
  have diff : firstDifferentField reversedActualIntervals keepObserved = some .intervalEdges := by
    decide
  have rejected : auditOriginalPrefix keepText.toByteArray 11 reversedActualIntervals =
      .differsAt .intervalEdges := by
    apply original_field_audit_reports_exactly_the_first_disagreement_of_an_authored_call.mpr
    refine ⟨keepsRec,keepCall,keepAnchor,auth,rfl,rfl,?_⟩
    rw [←reference]
    exact first_different_field_iff_earlier_fields_all_agree.mp diff
  refine ⟨?_,rfl,rfl,rfl,rejected,any_reported_field_error_is_not_a_positive_original_check rejected⟩
  intro e
  simpa only [reversedActualIntervals,List.mem_reverse] using witness.2.2.2.2.2.2.2.1 e

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2.IntervalActual599
