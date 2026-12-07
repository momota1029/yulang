import Yulang.I143FreeAxisFamily680
import Yulang.I143RecheckReject680

namespace Yulang.I143.C680.LatestCounterexample
open Yulang.I142.C677 (Input Declarative)
open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Outcome)

def source : Input 1 := FreeAxisFamily.input 31 0 1

theorem typed : Declarative source (.top,Common.rowEmpty) :=
  (FreeAxisFamily.family_exact 31 0 1 _).mpr (fun _ => CommonEffectTypeNormalisation.subtype_top _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 250000 in
set_option cbv.maxSteps 10000000 in
theorem empty_actual : (RecheckReject.resume source).alternatives.isEmpty = true := by cbv

set_option maxHeartbeats 0 in
set_option maxRecDepth 250000 in
set_option cbv.maxSteps 10000000 in
theorem actual_residual : (RecheckReject.resume source).residual.isSome = true := by cbv

theorem latest_not_complete :
    ¬ Yulang.I143.C678.CompletenessContractI143C678 (fun _ => RecheckReject.resume) := by
  intro contract
  have ok : source.Admissible := ⟨rfl,by simp [source,FreeAxisFamily.input]⟩
  obtain ⟨a,member,_,_,_⟩ := contract _ source ok _ typed
  rw [List.isEmpty_iff.mp empty_actual] at member
  exact List.not_mem_nil member

end Yulang.I143.C680.LatestCounterexample

#print axioms Yulang.I143.C680.LatestCounterexample.typed
#print axioms Yulang.I143.C680.LatestCounterexample.empty_actual
#print axioms Yulang.I143.C680.LatestCounterexample.latest_not_complete

#print axioms Yulang.I143.C680.LatestCounterexample.actual_residual
