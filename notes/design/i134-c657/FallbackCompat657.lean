import FallbackExtension657
import NegativeFinal
import PureReady

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C657Fallback

/-- In the actual ordinary examples, even a non-selected classification
with no dictionary is a previous result and is not passed to fallback. -/
theorem ordinary_nonselected_stays_previous657 (s : C657.Side) :
    ∃ p t, p.decision = C657.decision s ∧ ReleaseTokensWritten (C657.files s) p.prelude t ∧
      runExtendedFallback657 (C657.files s) C656OrdinaryData.q =
        some (.previous (stagedOrdinaryView656 ⟨⟨.elected p,none⟩,some t⟩)) := by
  obtain ⟨p,t,_,_,choice,release,old⟩ := C657.authored_negative_final657 s
  exact ⟨p,t,choice,release,extended_preserves_every_old657 old⟩

/-- The pure ordinary fixture is carried through with exactly its old
dictionary, not converted to the auxiliary literal-body payload. -/
theorem pure_ready_stays_previous657 :
    ∃ p t, p.inputs.source.argument.body.lower = [] ∧
      p.decision = .kept C656OrdinaryArgument.actualHead ∧
      ReleaseTokensWritten C657Pure.bundle p.prelude t ∧
      runExtendedFallback657 C657Pure.bundle C657Pure.q =
        some (.previous (stagedOrdinaryView656
          ⟨⟨.elected p,some (.string C657Pure.pureDictionary)⟩,some t⟩)) := by
  obtain ⟨p,t,_,empty,chosen,release,old⟩ := C657Pure.authored_pure_ready657
  exact ⟨p,t,empty,chosen,release,extended_preserves_every_old657 old⟩

#print axioms ordinary_nonselected_stays_previous657
#print axioms pure_ready_stays_previous657
end C657Fallback
