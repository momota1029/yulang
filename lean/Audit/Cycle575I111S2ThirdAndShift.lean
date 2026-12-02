import Yulang.GeneralDeclarativeI65I74SurfaceS2ThirdExact575
import Yulang.GeneralDeclarativeI65I74SurfaceS2Guards575

set_option maxRecDepth 14000
set_option maxHeartbeats 10000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.AuditThird575
open Third575 MethodRivals573

theorem exact_S2_third_is_not_a_positive_selection_certificate :
    ExactPrefix thirdFile 10 thirdCall (Emit574.emittedTape thirdFile 10) thirdTypedPrefix ∧
       ∀ sel, ¬ Selects thirdFile thirdCall sel :=
  ⟨the_real_recursive_where_input_has_an_exact_S2_prefix,
    the_same_S2_prefix_needs_no_positive_source_selection⟩

def movedLoop : RecBinder :=
  ⟨"loop","n",⟨475,489⟩,"next","loop","n"⟩

def movedRecReceipt : RecTyping :=
  ⟨10,"n",⟨468,471⟩,.intParam,returned 10,rhsType 10,labelKey "next"⟩

theorem moving_the_original_recursive_line_moves_its_int_receipt :
    WrittenRec fileWithTwoMethodRoles movedRecReceipt ∧
      movedRecReceipt.returnedSlot = 40 ∧ movedRecReceipt.rhsSlot = 41 := by
  exact ⟨⟨⟨⟨457,489⟩,.recursive movedLoop⟩,movedLoop,
    rfl,rfl,rfl,rfl,rfl,by decide +kernel,rfl,rfl,rfl,by decide,rfl⟩,rfl,rfl⟩

theorem moving_the_original_recursive_line_rejects_its_stale_raw_edge :
    SourceInterval fileWithTwoMethodRoles 11 actualCall (41,40) ∧
      ¬ SourceInterval fileWithTwoMethodRoles 11 actualCall (37,36) := by
  refine ⟨Or.inl ⟨10,movedLoop,rfl,rfl⟩,?_⟩
  intro e
  rcases e with ⟨i,r,found,eq⟩ | ⟨i,src,_⟩
  · have fstEq := congrArg Prod.fst eq
    change 37 = rhsType i at fstEq
    simp only [rhsType] at fstEq
    have k : i = 9 := by omega
    subst i
    change some (Statement.role "Spare" "a" "x" "show_pack" ⟨429,455⟩) =
      some (Statement.recursive r) at found
    have bad := Option.some.inj found
    cases bad
  · change (Sum.inr i : Nat ⊕ Nat) ∈ [Sum.inl 0] at src
    simp at src

#print axioms third_actual_call_typing
#print axioms the_real_recursive_where_input_has_an_exact_S2_prefix
#print axioms the_same_S2_prefix_needs_no_positive_source_selection
#print axioms exact_S2_third_is_not_a_positive_selection_certificate
#print axioms moving_the_original_recursive_line_moves_its_int_receipt
#print axioms moving_the_original_recursive_line_rejects_its_stale_raw_edge

#eval (thirdFile.text.utf8ByteSize,thirdTypedPrefix.call.unitSpan,
  thirdTypedPrefix.equations.length,thirdTypedPrefix.intervals,movedRecReceipt.annotation,
  movedRecReceipt.returnedSlot,movedRecReceipt.rhsSlot)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.AuditThird575
