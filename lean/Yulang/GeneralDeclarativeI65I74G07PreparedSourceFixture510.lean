import Yulang.GeneralDeclarativeI65I74G07PreparedWherePlacement510
import Yulang.GeneralDeclarativeI65I74G07PinnedSourceFixture510

set_option maxHeartbeats 18000000

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509

open RetainedFull445 (FullProblem liftProblem)
open GeneralDeclarativeWitnessNativePreparation360 (Prepared Layout prepare)
open GeneralDeclarativeWitnessScopedBindings359 (FrameKey)

def originalLeafKey510 : FrameKey := ⟨child509.occurrence,82,1⟩
def originalLeafLayout510 : Layout :=
  ⟨core509.current.ordinary,[(10,⟨21,21,21⟩)],[],fun _ => ⟨0,0,0⟩,fun _ _ => 0⟩

def oldPreparedLeaf510 : Prepared core509.current.environment originalLeafKey510 child509.demand originalLeafLayout510 :=
  (prepare core509.current.environment originalLeafKey510 child509.demand originalLeafLayout510).get
    (by decide +kernel)

def compiledLeafState510 : GeneralDeclarativeI65.State :=
  {core509 with current := {core509.current with ordinary := oldPreparedLeaf510.stage}}

def stagedLeafProblem510 : FullProblem :=
  liftProblem ⟨⟨compiledLeafState510,⟨fun _ _ _ _ => none⟩⟩,child509⟩

theorem compiler_preparation_is_not_safe_to_reimport_into_the_unupdated_original_snapshot510 :
    (prepareAndAnchorSource510 (atOriginalRequest510 problem509 child509) 0
      originalLeafKey510 originalLeafLayout510).isSome = false := by decide +kernel

theorem prep_in_the_real_updated_stage_reads_its_full_compiler_capture510 :
    (prepareAndAnchorSource510 stagedLeafProblem510 0 originalLeafKey510 originalLeafLayout510).map
      (fun a => let c := captureFromBindingRow510 a.bindings.row 10; (c.lower,c.center,c.upper)) =
    some (53,21,54) := by decide +kernel

theorem the_anchored_preparation_does_not_accept_wrong_source_occurrence_slot_or_a_missing_binder510 :
    (prepareAndAnchorSource510 stagedLeafProblem510 0 {originalLeafKey510 with occurrence := [61,4,1]}
      originalLeafLayout510).isSome = false ∧
    (prepareAndAnchorSource510 stagedLeafProblem510 1 originalLeafKey510 originalLeafLayout510).isSome = false ∧
    (prepareAndAnchorSource510 stagedLeafProblem510 0 originalLeafKey510
      {originalLeafLayout510 with spans := []}).isSome = false := by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
