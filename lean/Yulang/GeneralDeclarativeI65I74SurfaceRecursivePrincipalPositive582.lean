import Yulang.GeneralDeclarativeI65I74SurfaceRecursivePrincipalGoal582
import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereExamples579

set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582

open SurfaceA1Goal570.Positive Positive575 Keep575 Third575
open S3.NominalWhere579

theorem actual_show_pack_supplies_all_regular_input_premises :
    SyntaxScope thirdFile ∧ CallAt thirdFile 10 thirdCall ∧
      Emit574.emit thirdFile 10 = some (Emit574.emittedTape thirdFile 10) ∧
      WrittenPayload thirdFile 10 thirdCall (Emit574.emittedTape thirdFile 10)
        thirdTypedPrefix loopTyping := by
  obtain ⟨sc,ca⟩ := third_has_actual_syntax_and_call
  have ht := Emit574.executable_tape_has_every_original_field sc ca
  have hit : Items576.itemOrigin thirdFile 10 thirdCall =
      some (.earlierReturn 9 "loop" "n" 0) := by decide +kernel
  have lp : Lower576.lower (Emit574.emittedTape thirdFile 10) = some thirdTypedPrefix := by
    rw [Coherence576.lower_exact_tape_read_formula ht,hit]
    rfl
  exact ⟨sc,ca,rfl,ht,lp,the_real_recursive_where_input_has_an_exact_S2_prefix,
    List.mem_cons_self,⟨"loop",0,rfl,rfl⟩,rfl,rfl⟩

theorem actual_keep_supplies_all_regular_input_premises :
    SyntaxScope captureFile ∧ CallAt captureFile 10 captureCall ∧
      Emit574.emit captureFile 10 = some (Emit574.emittedTape captureFile 10) ∧
      WrittenPayload captureFile 10 captureCall (Emit574.emittedTape captureFile 10)
        keepTypedPrefix loopTyping := by
  have ht := Emit574.executable_tape_has_every_original_field capture_scope capture_call
  have hit : Items576.itemOrigin captureFile 10 captureCall =
      some (.earlierReturn 9 "loop" "n" 0) := by decide +kernel
  have lp : Lower576.lower (Emit574.emittedTape captureFile 10) = some keepTypedPrefix := by
    rw [Coherence576.lower_exact_tape_read_formula ht,hit]
    rfl
  exact ⟨capture_scope,capture_call,rfl,ht,lp,the_written_keep_typed_prefix_meets_every_S2_output_field,
    List.mem_cons_self,⟨"loop",0,rfl,rfl⟩,rfl,rfl⟩

/-- Both real calls apply the exact fixed goal. Their selected operands
and constraints agree, but only ShowPack already has a written where.
Neither premise simplifies a bound into an equality or grants K2. -/
theorem both_real_recursive_calls_apply_the_entire_fixed_goal
    (goal : SurfaceRecursivePrincipalGoal582) :
    ∃ (lower : Tape → Option ValueComponent) (a : ValueComponent) (sShow sKeep : Scheme),
      lower (Emit574.emittedTape thirdFile 10) = some a ∧
      lower (Emit574.emittedTape captureFile 10) = some a ∧
      a.retSlot = 36 ∧ a.rhsSlot = 37 ∧ a.itemSlot = 43 ∧ a.nextLabel = labelKey "next" ∧
      RegularSolution a sShow ∧ RegularSolution a sKeep ∧
      read (Emit574.emittedTape thirdFile 10) = some [seedReceipt] ∧
      read (Emit574.emittedTape captureFile 10) = some [] := by
  obtain ⟨lower,all⟩ := goal
  obtain ⟨scS,caS,emS,inS⟩ := actual_show_pack_supplies_all_regular_input_premises
  obtain ⟨scK,caK,emK,inK⟩ := actual_keep_supplies_all_regular_input_premises
  obtain ⟨a,s,ls,ar,ah,ai,an,_,_,solS⟩ := all _ _ _ _ _ _ scS caS emS inS
  obtain ⟨b,s',lk,br,bh,bi,bn,_,_,solK⟩ := all _ _ _ _ _ _ scK caK emK inK
  have same : b = a := by
    have hr : b.retSlot = a.retSlot := br.trans ar.symm
    have hh : b.rhsSlot = a.rhsSlot := bh.trans ah.symm
    have hi : b.itemSlot = a.itemSlot := bi.trans ai.symm
    have hn : b.nextLabel = a.nextLabel := bn.trans an.symm
    cases a
    cases b
    simp_all
  subst b
  exact ⟨lower,a,s,s',ls,lk,ar,ah,ai,an,solS,solK,
    three_original_sources_erase_no_pending_where.2.2,
    three_original_sources_erase_no_pending_where.2.1⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
