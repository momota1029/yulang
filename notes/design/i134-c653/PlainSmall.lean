import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Direct653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
set_option maxRecDepth 22000
set_option cbv.maxSteps 6000000
set_option maxHeartbeats 30000000
attribute [local cbv_eval] String.contains_char_eq

namespace C653PlainSmall

def files : List OriginalFile :=
  [⟨"entry.yu",(include_str "fixtures/plain-entry.yu").toUTF8⟩,
   ⟨"h.yu",(include_str "fixtures/plain-head.yu").toUTF8⟩]

def keepsWithLiteral (out : DirectRead) : Bool :=
  match out.scope.election,out.wire with
  | .kept h,some w => h.headerSite.path == "h.yu" && w.method.body == "ok" && w.firstEdges.length == 3
  | _,_ => false

theorem actual_small_direct_keeps :
    (runDirect files ⟨"entry.yu",9⟩).any keepsWithLiteral = true := by
  cbv

theorem actual_small_direct_has_written_result :
    ∃ out, DirectResultWritten files ⟨"entry.yu",9⟩ out ∧ keepsWithLiteral out = true := by
  cases got : runDirect files ⟨"entry.yu",9⟩ with
  | none => have h := actual_small_direct_keeps; simp [got] at h
  | some x =>
    have h := actual_small_direct_keeps
    rw [got] at h
    exact ⟨x,(direct_result_exact _ _ _).mp got,h⟩

#print axioms actual_small_direct_has_written_result

end C653PlainSmall
