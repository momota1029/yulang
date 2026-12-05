import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Scope653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
set_option maxRecDepth 20000
set_option cbv.maxSteps 4000000
set_option maxHeartbeats 22000000
attribute [local cbv_eval] String.contains_char_eq

def files : List OriginalFile :=
  [⟨"entry.yu",(include_str "fixtures/small-entry.yu").toUTF8⟩,
   ⟨"h.yu",(include_str "fixtures/small-head.yu").toUTF8⟩]

theorem actual_bytes_lexical : (guardedInput files ⟨"entry.yu",7⟩).isSome = true := by
  cbv

theorem actual_bytes_have_source :
    ∃ p, SourceIngress files ⟨"entry.yu",7⟩ p := by
  cases x : guardedInput files ⟨"entry.yu",7⟩ with
  | none => have h := actual_bytes_lexical; simp [x] at h
  | some p => exact ⟨p,(source_ingress_exact _ _ _).mp x⟩

#print axioms actual_bytes_have_source
