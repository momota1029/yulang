import Yulang.GeneralDeclarativeI65I74SurfaceSourceJoint590
import Yulang.GeneralDeclarativeI65I74SurfaceJointContrast590
import Yulang.GeneralDeclarativeI65I74SurfaceRunnerDomain588

/-! Apply the strengthened relation to original, nonempty source
examples; they have the same inferred component, not the same authored
role demand or the same diagnostic outcome. -/
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace Joint590

open SurfaceA1Goal570.Positive Positive575 Third575 Keep575
open RootRouting584
open S3 S3.Runner588

theorem real_showpack_file_gets_the_joint_receipt :
    ∃ st out packet, ReplayedJoint thirdFile 10 5 thirdCall thirdTypedPrefix loopTyping st out packet := by
  have actual := actual_show_pack_supplies_all_regular_input_premises
  obtain ⟨p,r,st,out,packet,rec⟩ :=
    scoped_original_file_supplies_a_single_joint_solution_and_route actual.1 actual.2.1
      (show RootRole thirdFile thirdCall 5 "ShowPack" from rfl)
      (show thirdCall.item.value = .recCall "loop" 0 from rfl)
  have eq := Option.some.inj (rec.authoredPrefix.executablePrefix.symm.trans
    actual.2.2.2.executablePrefix)
  subst p
  have mem : r ∈ [loopTyping] := rec.authoredPrefix.recursiveEntry
  have e := List.mem_singleton.mp mem
  subst r
  exact ⟨st,out,packet,rec⟩

theorem real_keep_file_gets_the_joint_receipt :
    ∃ st out packet, ReplayedJoint captureFile 10 7 captureCall keepTypedPrefix loopTyping st out packet := by
  have actual := actual_keep_supplies_all_regular_input_premises
  obtain ⟨p,r,st,out,packet,rec⟩ :=
    scoped_original_file_supplies_a_single_joint_solution_and_route actual.1 actual.2.1
      (show RootRole captureFile captureCall 7 "Keep" from rfl)
      (show captureCall.item.value = .recCall "loop" 0 from rfl)
  have eq := Option.some.inj (rec.authoredPrefix.executablePrefix.symm.trans
    actual.2.2.2.executablePrefix)
  subst p
  have mem : r ∈ [loopTyping] := rec.authoredPrefix.recursiveEntry
  have e := List.mem_singleton.mp mem
  subst r
  exact ⟨st,out,packet,rec⟩

theorem real_keep_and_showpack_share_inference_but_not_positive_file_acceptance :
    inferWrittenRecursiveScheme (Emit574.emittedTape thirdFile 10) =
      some (actualRecursiveComponent,fromKnownCache actualRecursiveComponent) ∧
    inferWrittenRecursiveScheme (Emit574.emittedTape captureFile 10) =
      some (actualRecursiveComponent,fromKnownCache actualRecursiveComponent) ∧
    (∀ r w, checkOriginalFile588 thirdFile 10 (.source r) (.source w) = false) ∧
    (∃ r w, r.dictionary = captureDictionary ∧
      checkOriginalFile588 captureFile 10 (.source r) (.source w) = true) := by
  obtain ⟨_,_,_,shown⟩ := real_showpack_file_gets_the_joint_receipt
  obtain ⟨_,_,_,kept⟩ := real_keep_file_gets_the_joint_receipt
  obtain ⟨p,r,w,lower,dict,gate⟩ :=
    authored_file_gate_has_every_independent_positive_dictionary
      capture_scope capture_call capture_same_dictionary
  obtain ⟨_,same⟩ := common_lowered_packet_has_original_root_and_context capture_scope capture_call lower
  have run : surfaceRunner588.lower captureFile 10 = some p := lower
  have ok : checkOriginalFile588 captureFile 10 (.source r) (.source w) = true := by
    unfold checkOriginalFile588
    rw [run]
    simpa [check,surfaceRunner588,same.1,same.2.1] using gate
  have sc := actual_show_pack_supplies_all_regular_input_premises
  exact ⟨shown.realSolver,kept.realSolver,
    no_independent_selection_rules_out_accepted_file_arm sc.1 sc.2.1
      the_same_S2_prefix_needs_no_positive_source_selection,r,w,dict,ok⟩

theorem actual_36_37_43_are_not_identified_by_the_joint_type_equality :
    actualRecursiveComponent.physical retNode = 36 ∧
    actualRecursiveComponent.physical rhsNode = 37 ∧
    actualRecursiveComponent.physical itemNode = 43 ∧
    Function.Injective actualRecursiveComponent.physical ∧
    ∀ n, Across (bottomInstantiation (fromKnownCache actualRecursiveComponent)) (.inl n)
      (explicitLoop (labelKey "next")) () ∧
    Across (explicitLoop (labelKey "next")) ()
      (bottomInstantiation (fromKnownCache actualRecursiveComponent)) (.inl n) := by
  obtain ⟨_,_,_,read⟩ := real_showpack_file_gets_the_joint_receipt
  exact ⟨rfl,rfl,rfl,read.separate,all_bottom_slots_observe_the_identical_recursive_value _⟩

end Joint590
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
