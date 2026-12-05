import JointIntroduction659
import NegativeFinal

open C659
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C659Actual

def nonselectedDecision (p : ScopedTypedWhere654) (t : ReleaseTokens654) : FinalView655 :=
  stagedOrdinaryView656 ⟨⟨.elected p,none⟩,some t⟩

/-- The actual hidden case and the two original ambiguous child orders
have genuine decisions, retained earlier release, no dictionary, and
the corrected physical graph—not an input failure or an invented match. -/
theorem actual_nonselected_joint659 (s : C657.Side) :
    ∃ p t, TypedElectionWritten (C657.files s) C656OrdinaryData.q p ∧
      p.decision = C657.decision s ∧ ReleaseTokensWritten (C657.files s) p.prelude t ∧
      runJoint (C657.files s) C656OrdinaryData.q =
        some ⟨nonselectedDecision p t,some (makeGraph p.inputs.source)⟩ := by
  obtain ⟨p,t,typed,_,choose,tokens,old⟩ := C657.authored_negative_final657 s
  have v : runFinalView655 (C657.files s) C656OrdinaryData.q =
      some (nonselectedDecision p t) := old
  have row : ordinaryInput (nonselectedDecision p t) = some p.inputs.source := rfl
  exact ⟨p,t,typed,choose,tokens,joint_from_actual_old_read659 v row⟩

#print axioms actual_nonselected_joint659
end C659Actual
