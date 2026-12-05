import IngressBase

open C656Ingress
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C656IngressPrivate

set_option maxRecDepth 37000
set_option maxHeartbeats 90000000
set_option cbv.maxSteps 18000000
attribute [local cbv_eval] String.contains_char_eq

theorem actual_result :
    (guardedInput (inputs effectText hiddenText) occurrence).any (observed ["E"] 0 182 23) = true := by
  cbv

theorem original_ingress :
    ∃ p, SourceIngress (inputs effectText hiddenText) occurrence p ∧ observed ["E"] 0 182 23 p = true :=
  ingress_witness_from_run actual_result

#print axioms original_ingress
end C656IngressPrivate
