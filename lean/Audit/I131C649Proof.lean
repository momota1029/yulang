import Lean
import Yulang.GeneralDeclarativeI65I74SurfaceA2I131Forward649
import Audit.I131C648SourceInstances

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open I125Upper643

theorem nested_prepared_complete649 (p : PackedEntry)
    (prepared : prepareEntry648 nestedFiles648 authoredSite648 = some p)
    (same : p.emit.toUTF8 = Nested631.file.emit.toUTF8)
    (atRow : p.blocks.length = Nested631.file.consumerRow) :
    ∃ r w out, AnswerWritten646 p.emit.toUTF8 p.blocks.length nestedSource648 r w ∧
      TracedAnswerWritten nestedFiles648 p r w out ∧
      checkPilot648 nestedFiles648 authoredSite648 out = true :=
  apply_nested_prepared648 scoped_known_direct_visibility_holds649 p prepared same atRow

theorem direct_prepared_complete649 (p : PackedEntry)
    (prepared : prepareEntry648 directFiles648 authoredSite648 = some p)
    (same : p.emit.toUTF8 = directRight635.emit.toUTF8)
    (atRow : p.blocks.length = directRight635.consumerRow) :
    ∃ r w out, AnswerWritten646 p.emit.toUTF8 p.blocks.length directSource648 r w ∧
      TracedAnswerWritten directFiles648 p r w out ∧
      checkPilot648 directFiles648 authoredSite648 out = true :=
  apply_direct_prepared648 scoped_known_direct_visibility_holds649 p prepared same atRow

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

#check scoped_known_direct_visibility_holds649
#print axioms scoped_known_direct_visibility_holds649
#print axioms nested_prepared_complete649
#print axioms direct_prepared_complete649
#print axioms separator_score649
#print axioms role_answer_alignment649
#print axioms upper_answer_alignment649
#print axioms upper_collision_alignment649

set_option maxHeartbeats 0
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext,``Classical.choice,``Quot.sound]
  let mut oldModules := #[]
  let mut newModules := #[]
  let mut oldChecked : Nat := 0
  let mut newChecked : Nat := 0
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[idx.toNat]!.toString
      if (mod.splitOn "I131").length > 1 then
        if mod.endsWith "649" || mod.endsWith "649Proof" then
          unless newModules.contains mod do newModules := newModules.push mod
          newChecked := newChecked + 1
        else
          unless oldModules.contains mod do oldModules := oldModules.push mod
          oldChecked := oldChecked + 1
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "unexpected axiom {ax} in {mod}: {name}"
  unless oldModules.size == 11 && newModules.size == 6 do
    throwError "unexpected audit module set (old {oldModules}; new {newModules})"
  logInfo m!"PASS {oldChecked} inherited declarations in {oldModules.size} modules and {newChecked} new declarations in {newModules.size} modules; only standard axioms"
