import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Final655

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

set_option maxRecDepth 18000
set_option cbv.maxSteps 10000000
set_option maxHeartbeats 65000000
attribute [local cbv_eval] String.contains_char_eq

namespace C655SmallUpperStatic

def fs : List OriginalFile :=
  [⟨"e.yu",(include_str "fixtures/small-static-entry.yu").toUTF8⟩,
   ⟨"h.yu",(include_str "fixtures/small-static-child.yu").toUTF8⟩]

def q : OriginalOccurrence := ⟨"e.yu",3⟩

def result (o : FinalView655) : Bool :=
  match o.ruling with
  | .prior u =>
    match u.retained.priority with
    | .upper (.staticRejected s) =>
      s.faults.map (fun f => (f.kind,f.method.name,f.implementation.site.path)) ==
        [(.missing,"m","h.yu"),(.unexpected,"other","h.yu")] &&
          u.releaseTokens.isNone && u.retained.wire.isNone && o.generatedDictionary.isNone
    | _ => false
  | _ => false

theorem actual_private_upper_static_computes :
    (runFinalView655 fs q).any result = true := by
  cbv

theorem actual_private_upper_static_is_written :
    ∃ x, FinalViewWritten655 fs q x ∧ result x = true := by
  cases rd : runFinalView655 fs q with
  | none => have h := actual_private_upper_static_computes; simp [rd] at h
  | some x =>
    have h := actual_private_upper_static_computes
    rw [rd] at h
    exact ⟨x,(final_view_exact655 _ _ _).mp rd,h⟩

#print axioms actual_private_upper_static_is_written

end C655SmallUpperStatic
