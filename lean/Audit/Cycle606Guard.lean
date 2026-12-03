import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RootReceipt606
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectActual604

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PreHead.GuardExamples
open SurfaceA2Goal594 SurfaceA2Goal594.Actual S1 S1.File596 S5
open Inspect.Examples Payload
open SurfaceA1Goal570 (itemType returned labelKey)

def twoRecursiveOriginals : File :=
  fileOf (rows (.named "rose") (.named "rose") recLabelCall ++
    [.call {recLabelCall with binding := "later"}])

def beforeEmptyChild : File :=
  fileOf (emptyChild604.rows.dropLast.map SurfaceA1Goal570.Located.value ++ [.call recLabelCall])

theorem original_probe_guard_applies_to_actual_keep_and_label :
    (∃ p ss reached flag out, rosterOriginal keepsRec.text.toByteArray 11 = some (p,ss) ∧
      ExactOriginalRoster keepsRec.text.toByteArray keepsRec 11 keepCall p ss ∧
      DemandGate.readOriginalDemandRoot keepsRec.text.toByteArray 11 = some reached ∧
      checkRoot keepsRec.text.toByteArray 11 = some flag ∧
      guardOriginalFirstProbe keepsRec.text.toByteArray 11 = some out ∧
      ExactGuardedOutcome keepsRec.text.toByteArray keepsRec 11 keepCall p ss reached flag out) ∧
    (∃ p ss reached flag out, rosterOriginal inspectsRec.text.toByteArray 11 = some (p,ss) ∧
      ExactOriginalRoster inspectsRec.text.toByteArray inspectsRec 11 recLabelCall p ss ∧
      DemandGate.readOriginalDemandRoot inspectsRec.text.toByteArray 11 = some reached ∧
      checkRoot inspectsRec.text.toByteArray 11 = some flag ∧
      guardOriginalFirstProbe inspectsRec.text.toByteArray 11 = some out ∧
      ExactGuardedOutcome inspectsRec.text.toByteArray inspectsRec 11 recLabelCall p ss reached flag out) := by
  have c := original_keep_and_label_supply_fixed_goal_premises
  exact ⟨original_file_root_gate_precedes_the_ordinary_first_probe _ _ _ _ c.1.1 c.1.2,
    original_file_root_gate_precedes_the_ordinary_first_probe _ _ _ _ c.2.1 c.2.2⟩

def guardControls : IO Unit := do
  let b := twoRecursiveOriginals.text.toByteArray
  let some good@(.stopsAtRecursiveRoot d observed step) := guardOriginalFirstProbe b 11
    | throw (IO.userError "first reached root did not stop")
  let some later@(.stopsAtRecursiveRoot laterD _ laterStep) := guardOriginalFirstProbe b 12
    | throw (IO.userError "second reached root did not stop")
  if !checkGuardClaim b 11 good || !checkGuardClaim b 12 later ||
    checkGuardClaim b 12 good || checkGuardClaim b 11 later ||
    d.clauseByte != laterD.clauseByte || step.targetPort != laterStep.targetPort ||
    step.sourcePort != itemType 11 || laterStep.sourcePort != itemType 12 then
    throw (IO.userError "source receipt was not tied to each distinct original call")
  let forged : List GuardedOutcome := [
      .stopsAtRecursiveRoot {d with callOwner := 12} observed step,
      .stopsAtRecursiveRoot {d with childRole := d.childRole + 1} observed step,
      .stopsAtRecursiveRoot {d with outputByte := d.outputByte + 1} observed step,
      .stopsAtRecursiveRoot d observed {step with targetPort := step.sourcePort},
      .stopsAtRecursiveRoot d observed {step with sourcePort := step.targetPort},
      .stopsAtRecursiveRoot d observed {step with label := step.label + 1},
      .stopsAtRecursiveRoot d (.named 10 (labelKey "next") (itemType 11)) step]
  for claim in forged do
    if checkGuardClaim b 11 claim then
      throw (IO.userError "mutable source stamp, observed root or physical edge forged a stop")
  let empty := beforeEmptyChild.text.toByteArray
  let some (.noChildHead _) := runOriginal empty 12
    | throw (IO.userError "absent child fixture does not actually skip ordinary scanning")
  let some (.stopsAtRecursiveRoot _ _ s) := guardOriginalFirstProbe empty 12
    | throw (IO.userError "absence of child candidates improperly outranked the reached root")
  if s.recOwner != 10 || s.sourcePort != itemType 12 || s.targetPort != returned 10 then
    throw (IO.userError "empty-child stop lacks correct physical witnesses")
  for (c,q) in [(keepsRec,11), (bothLabel604,11), (wrongAzure,11)] do
    let raw := c.text.toByteArray
    if guardOriginalFirstProbe raw q != (runOriginal raw q).map .ordinaryProbe then
      throw (IO.userError "nonstop flow changed the existing ordinary trace")
  IO.println "PASS verified same-file call isolation, seven altered stop claims, empty-child root precedence and preserved ordinary traces"

#eval guardControls

#print axioms original_file_root_gate_precedes_the_ordinary_first_probe
#print axioms check_guarded_claim_recomputes_the_exact_file_result
#print axioms validated_prehead_stop_retains_its_original_call_and_item_port
#print axioms a_certified_prehead_stop_does_not_replay_at_another_call
#print axioms original_probe_guard_applies_to_actual_keep_and_label

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PreHead.GuardExamples
