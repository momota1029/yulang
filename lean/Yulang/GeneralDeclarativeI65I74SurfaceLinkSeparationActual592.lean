import Yulang.GeneralDeclarativeI65I74SurfaceOriginalFileLinkActual592
import Yulang.GeneralDeclarativeI65I74SurfaceLinkErasureBoundary592
import Yulang.GeneralDeclarativeI65I74SurfaceReachedProbeLinks592
import Yulang.GeneralDeclarativeI65I74SurfaceSourceJointActual590

/-! A union of verified links is not a selected dependency graph.
The Keep certificate ignores another impl's where, while full syntax
authentication still requires that independent original link. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Lexical592

open SurfaceA1Goal570.Positive S2 S2.S3 S2.S3.Acceptance589
open S2.RecursivePrincipal582 S2.RecursivePrincipal582.SolvedWhere583
open S2.RecursivePrincipal582.RootRouting584 S2.RecursivePrincipal582.Joint590
open S2.Third575 S2.Positive575 S2.S3.NominalWhere579

def unselectedWhereInKeep : Link := ⟨6,.whereRole,2⟩

theorem genuine_keep_receipt_survives_an_unselected_where_deletion_but_the_tape_does_not :
    ∃ t p st, OriginalPositiveLinkReplay captureFile 10 writtenKeepReport captureCall t p st 7 "Keep" ∧
      SelectedLinkReceipt (dropOneLink t unselectedWhereInKeep) 10 st writtenKeepReport p.call.item 7 ∧
      Lower576.lower (dropOneLink t unselectedWhereInKeep) = some p ∧
      Lower578.lower (dropOneLink t unselectedWhereInKeep) = some st ∧
      checkLinkField captureFile (dropOneLink t unselectedWhereInKeep) = false ∧
      ¬ ExactTape captureFile 10 captureCall (dropOneLink t unselectedWhereInKeep) := by
  obtain ⟨t,p,st,replay,item⟩ := genuine_keep_application_has_all_selected_link_and_byte_evidence
  have loc : OriginalLink captureFile unselectedWhereInKeep :=
    ⟨captureImpl2,⟨⟨269,287⟩,⟨"a","ShowAtom"⟩⟩,rfl,rfl,
      "show_atom","a","x",⟨59,85⟩,rfl⟩
  have seen := (replay.exactTape.allLinks _).mpr loc
  have gone : unselectedWhereInKeep ∉ (dropOneLink t unselectedWhereInKeep).links := by
    intro h
    exact (of_decide_eq_true (List.mem_filter.mp h).2) rfl
  have remain :
      SelectedLinkReceipt (dropOneLink t unselectedWhereInKeep) 10 st writtenKeepReport p.call.item 7 := by
    apply (selected_link_receipt_only_reads_the_listed_fibers (t := t)
      (u := dropOneLink t unselectedWhereInKeep) ?_).mp replay.selectionUses
    intro i site mem
    apply (dropping_a_link_of_another_owner_keeps_this_fiber t unselectedWhereInKeep i site ?_).symm
    intro bad
    change (6 : Nat) = i at bad
    subst i
    rw [item] at mem
    have absent : ∀ s : LinkSite,
        (6,s) ∉ chosenSites 10 writtenKeepReport (.earlierReturn 9 "loop" "n" 0) := by
      intro site h
      have m : 6 ∈ (chosenSites 10 writtenKeepReport (.earlierReturn 9 "loop" "n" 0)).map Prod.fst :=
        List.mem_map.mpr ⟨(6,site),h,rfl⟩
      change (6 : Nat) ∈ [10,10,8,8,8,9,9] at m
      exact (by decide : (6 : Nat) ∉ [10,10,8,8,8,9,9]) m
    exact absent site mem
  have cut := losing_one_actual_link_preserves_both_lowerer_outputs_but_not_exact_source
    unselectedWhereInKeep seen gone replay.exactTape
  exact ⟨t,p,st,replay,remain,cut.1.trans replay.typed,cut.2.1.trans replay.lowered,
    deleting_a_written_link_fails_the_link_check loc gone,cut.2.2⟩

theorem actual_recursive_showpack_probe_joins_the_same_written_where_links :
    ∃ st, Lower578.lower (Emit574.emittedTape thirdFile 10) = some st ∧
      ProbeLinkReceipt thirdFile 10 thirdCall (Emit574.emittedTape thirdFile 10) thirdTypedPrefix st
        actualRecursiveComponent (fromKnownCache actualRecursiveComponent)
        (SolvedWhere583.expectedProbe actualRecursiveComponent seedReceipt) := by
  obtain ⟨st,out,packet,j⟩ := real_showpack_file_gets_the_joint_receipt
  obtain ⟨sc,ca⟩ := third_has_actual_syntax_and_call
  have hp := j.authoredPrefix
  obtain ⟨p',s',typed,_,lower,es⟩ := Lower578.exact_lower_of_source sc ca hp.tape
  have ep := Option.some.inj (typed.symm.trans hp.executablePrefix)
  have et := Option.some.inj (lower.symm.trans j.stage)
  subst p' s'
  exact ⟨st,j.stage,written_solved_probe_has_original_lexical_links sc ca hp.tape hp.prefixExact es
    actual_showpack_has_a_certified_nonempty_lexical_probe⟩

end Lexical592
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
