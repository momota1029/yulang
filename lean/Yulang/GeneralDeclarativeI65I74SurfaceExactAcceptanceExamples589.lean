import Yulang.GeneralDeclarativeI65I74SurfaceFileIngress589

/-! Apply the exact-reference contract to the two non-vacuous authored
examples. The two missing fields in the old readback are exhibited
separately, not merely by one wire that changes both fields. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
namespace Acceptance589

open Runner588
open SurfaceA1Goal570.Positive
open InputCoordinates475 (rawAt)

theorem actual_seed_satisfies_exact_reference_and_is_accepted :
    ∃ p r w, surfaceRunner588.lower seedFile 10 = some p ∧
      ExactReference seedFile 10 seedCall p r w ∧ r.dictionary = seedDictionary ∧
      checkOriginalFile588 seedFile 10 (.source r) (.source w) = true := by
  obtain ⟨_,r,w,_,ids,ok⟩ := actual_seed_complete_in_combined_surface_runner
  obtain ⟨p,lp,ref⟩ := accepted_file_has_exact_independent_reference seed_scope seed_call ok
  have again := exact_independent_reference_is_accepted_by_file seed_scope seed_call lp ref
  exact ⟨p,r,w,lp,ref,ids,again⟩

theorem actual_recursive_keep_satisfies_exact_reference_and_is_accepted :
    ∃ p r w, surfaceRunner588.lower captureFile 10 = some p ∧
      ExactReference captureFile 10 captureCall p r w ∧ r.dictionary = captureDictionary ∧
      checkOriginalFile588 captureFile 10 (.source r) (.source w) = true := by
  obtain ⟨_,r,w,_,ids,ok⟩ := actual_recursive_keep_complete_in_combined_surface_runner
  obtain ⟨p,lp,ref⟩ := accepted_file_has_exact_independent_reference capture_scope capture_call ok
  have again := exact_independent_reference_is_accepted_by_file capture_scope capture_call lp ref
  exact ⟨p,r,w,lp,ref,ids,again⟩

theorem deleting_raw_window_alone_preserves_old_readback
    {f : File} {q : Nat} {c : Call} {p : Packet} {r : SelectedReport} {w : SurfaceWire}
    (sc : SyntaxScope f) (ca : CallAt f q c) (lp : surfaceRunner588.lower f q = some p)
    (ref : ExactReference f q c p r w) :
    let cut : SurfaceWire := {w with rawAddresses := []}
    ReadsProblem p.problem q r cut ∧
      (∃ sel, ExactSelectedReport f c sel r.dictionary r ∧ ReadsMarks f c sel cut) ∧
      cut.receiverRowOrdinal = 0 ∧ cut.steps = [] ∧
      checkOriginalFile588 f q (.source r) (.source cut) = false := by
  dsimp
  let cut : SurfaceWire := {w with rawAddresses := []}
  have ran := exact_independent_reference_is_accepted_by_file sc ca lp ref
  obtain ⟨sp,pr,⟨recv,addr,steps⟩,s,report,marks⟩ := ref
  have cutRead : ReadsProblem p.problem q r cut :=
    ⟨pr.1,by simp [cut],pr.2.2⟩
  have diff : cut ≠ w := by
    intro equal
    have e : [] = w.rawAddresses := congrArg SurfaceWire.rawAddresses equal
    rw [addr,literal_lower_keeps_raw_equations_in_exact_order sc ca lp] at e
    simp [Raw576.equations] at e
  have direct : check surfaceRunner588 p (.source r) (.source w) = true := by
    simpa [checkOriginalFile588,lp] using ran
  exact ⟨cutRead,⟨s,report,marks⟩,recv,steps,
    different_original_report_or_wire_is_not_accepted_by_common_runner ca lp ⟨sp.1,sp.2.1⟩ direct (.inr diff)⟩

theorem actual_seed_has_two_independent_missing_wire_checks :
    ∃ p r w, surfaceRunner588.lower seedFile 10 = some p ∧
      ExactReference seedFile 10 seedCall p r w ∧
      let cut : SurfaceWire := {w with rawAddresses := []}
      let step : SurfaceWire := {w with steps := [(0,0)]}
      (∃ s, ExactSelectedReport seedFile seedCall s r.dictionary r ∧
        ReadsProblem p.problem 10 r cut ∧ ReadsMarks seedFile seedCall s cut ∧
        ReadsProblem p.problem 10 r step ∧ ReadsMarks seedFile seedCall s step) ∧
      cut.steps = [] ∧ step.rawAddresses = List.range (rawAt p.problem).equations.length ∧
      checkOriginalFile588 seedFile 10 (.source r) (.source cut) = false ∧
      checkOriginalFile588 seedFile 10 (.source r) (.source step) = false := by
  obtain ⟨p,r,w,lp,ref,_,ok⟩ := actual_seed_satisfies_exact_reference_and_is_accepted
  have hcut := deleting_raw_window_alone_preserves_old_readback seed_scope seed_call lp ref
  obtain ⟨s,rep,marks⟩ := ref.2.2.2
  have ws : w.steps = [] := ref.2.2.1.2.2
  have diff : ({w with steps := [(0,0)]} : SurfaceWire) ≠ w := by
    intro h
    have e : [(0,0)] = w.steps := congrArg SurfaceWire.steps h
    simp [ws] at e
  have direct : check surfaceRunner588 p (.source r) (.source w) = true := by
    simpa [checkOriginalFile588,lp] using ok
  have no := different_original_report_or_wire_is_not_accepted_by_common_runner (r' := r) seed_call lp
    ⟨ref.1.1,ref.1.2.1⟩ direct (.inr diff)
  exact ⟨p,r,w,lp,ref,⟨s,rep,hcut.1,marks,ref.2.1,marks⟩,ws,ref.2.2.1.2.1,hcut.2.2.2.2,no⟩

end Acceptance589
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
