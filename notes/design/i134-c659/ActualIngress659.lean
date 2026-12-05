import SharedGraph659
import ReceiptInputs657
import OrdinaryPrelude

open C657Receipt
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C659Actual
open C659
set_option maxRecDepth 20000
set_option maxHeartbeats 25000000

def activeInput : InputRead := ⟨activeArgument,[actual]⟩
def pureInput : InputRead := ⟨pureArgument,[actual]⟩

theorem active_guarded : guardedInput active call = some activeInput :=
  C656OrdinaryPrelude.guarded_read

theorem pure_guarded : guardedInput pureFiles call = some pureInput :=
  C657Pure.guarded_read

theorem actual_corrected_graphs659 :
    runGraph active call = some (makeGraph activeInput) ∧
    runGraph pureFiles call = some (makeGraph pureInput) := by
  exact ⟨by simp [runGraph,active_guarded],by simp [runGraph,pure_guarded]⟩

#print axioms actual_corrected_graphs659
end C659Actual
