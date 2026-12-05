import NegativeInputs
import NegativePrelude
import Yulang.GeneralDeclarativeI65I74SurfaceA2I134OrdinaryNegative657

open C656OrdinaryData C656OrdinaryArgument C656OrdinaryPrelude C656OrdinaryElection
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open I125Upper643

namespace C657
set_option maxRecDepth 44000
set_option maxHeartbeats 90000000
set_option cbv.maxSteps 19000000
attribute [local cbv_eval] String.contains_char_eq

def decision : Side → OriginalElection | .hidden => .noMatch | _ => .ambiguous

theorem hidden_loaded_not_visible : (whereInp .hidden).source.loaded = [hidHead] ∧
    (whereInp .hidden).visible = [] := ⟨rfl,by cbv⟩

theorem ordinary_two_sites :
    (whereInp .ourPub).visible = [(ourHead 0 0,[]),(pubHead 1 49,[])] ∧
    (whereInp .pubOur).visible = [(pubHead 0 0,[]),(ourHead 1 49,[])] ∧
    (ourHead 0 0).headerSite ≠ (pubHead 1 49).headerSite ∧
    (pubHead 0 0).headerSite ≠ (ourHead 1 49).headerSite := by
  refine ⟨by cbv,by cbv,by decide,by decide⟩

theorem written_decision (s : Side) :
    WhereElectionWritten (whereInp s).receiver (whereInp s).visible (decision s) := by
  have visit_our (r i : Nat) : WrittenVisit (ourHead r i).head.first receiver .captureOrMatch := by
    have spec := executable_visit_written (ourHead r i).head.first receiver
    have calcEq : visit (ourHead r i).head.first receiver = .captureOrMatch := by cbv
    exact calcEq ▸ spec
  have visit_pub (r i : Nat) : WrittenVisit (pubHead r i).head.first receiver .captureOrMatch := by
    have spec := executable_visit_written (pubHead r i).head.first receiver
    have calcEq : visit (pubHead r i).head.first receiver = .captureOrMatch := by cbv
    exact calcEq ▸ spec
  cases s with
  | hidden =>
    exact hidden_rows_no_match657 (by rfl) hidden_loaded_not_visible.2
  | ourPub =>
    rw [ordinary_two_sites.1]
    exact (two_capturing_rows_ambiguous657 (by rfl) (visit_our 0 0) (visit_pub 1 49)).1
  | pubOur =>
    rw [ordinary_two_sites.2.1]
    exact (two_capturing_rows_ambiguous657 (by rfl) (visit_our 1 49) (visit_pub 0 0)).2

theorem written_typed (s : Side) :
    ∃ p, TypedElectionWritten (files s) q p ∧ p.inputs = whereInp s ∧ p.decision = decision s := by
  obtain ⟨pre,run,src,_,_,relative⟩ := actual_prelude_and_receiver656
  let p : ScopedTypedWhere654 := ⟨stat s,whereInp s,pre,decision s⟩
  have agree : WherePreludeAgrees pre (whereInp s) := by
    unfold WherePreludeAgrees
    rw [src]
    exact ⟨rfl,rfl,rfl,relative⟩
  have prelude : runPrelude (files s) q = some pre := (variant_prelude s).trans run
  exact ⟨p,⟨original_static_sound _ _ _ (variant_static s),rfl,
    (original_where_input_exact _ _ _ _).mp (original_where_inp s),
    (original_prelude_exact _ _ _).mp prelude,agree,written_decision s⟩,rfl,rfl⟩

/-- Complete authored child variants of the same 567-byte entry: both
textual orders of the two visible heads are ambiguous, whereas the
loaded private child is a non-match. Neither has a ready dictionary. -/
theorem authored_negative_final657 (s : Side) :
    ∃ p t, TypedElectionWritten (files s) q p ∧ p.inputs = whereInp s ∧
      p.decision = decision s ∧ ReleaseTokensWritten (files s) p.prelude t ∧
      runFinalView655 (files s) q =
        some (stagedOrdinaryView656 ⟨⟨.elected p,none⟩,some t⟩) := by
  obtain ⟨p,typed,inp,dec⟩ := written_typed s
  have absent : ∀ h, p.decision ≠ .kept h := by
    rw [dec]
    cases s <;> intro h w <;> contradiction
  let fr : Frontier655 := ⟨variantRoot s,callBlock,terms⟩
  have parsed : PartsWritten655 callBlock.text terms :=
    (parse_parts_exact655 _ _).mp (by cbv)
  have front : FrontierWritten655 (files s) q fr := ⟨variant_entry s,variant_call s,parsed⟩
  have ordinary : upperEnvelopeMarker fr.parts.receiver = false := by cbv
  obtain ⟨t,bytes,last⟩ := original_nonselected_ordinary_lifts657 front ordinary typed absent
  exact ⟨p,t,typed,inp,dec,bytes,last⟩

#print axioms hidden_loaded_not_visible
#print axioms ordinary_two_sites
#print axioms written_decision
#print axioms authored_negative_final657
end C657
