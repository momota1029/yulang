import Yulang.GeneralDeclarativeI65I74SurfaceS2Goal575
import Yulang.GeneralDeclarativeI65I74SurfaceA1Positive570
import Yulang.GeneralDeclarativeI65I74SurfaceS1MethodRivals573

set_option maxRecDepth 13000
set_option maxHeartbeats 8000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Positive575
open SurfaceA1Goal570.Positive S1.MethodRivals573

def Reaches (lower : Tape → Option TypedPrefix) (f : File) (q : Nat) (c : Call) : Prop :=
  ∃ t p, Emit574.emit f q = some t ∧ ExactTape f q c t ∧
    lower t = some p ∧ ExactPrefix f q c t p

/-- The fixed theorem's only input hypotheses are simultaneously true
for real files. The same hypothetical lowerer is applied to all three. -/
theorem real_inputs_use_the_same_frozen_S2_goal (fixed : SurfaceS2Goal575) :
    ∃ lower, Reaches lower seedFile 10 seedCall ∧
      Reaches lower captureFile 10 captureCall ∧
      Reaches lower fileWithTwoMethodRoles 11 actualCall := by
  obtain ⟨lower,proof⟩ := fixed
  exact ⟨lower,proof _ _ _ seed_scope seed_call,proof _ _ _ capture_scope capture_call,
    proof _ _ _ both_written_roles_are_in_scope_before_selection.1
      both_written_roles_are_in_scope_before_selection.2.1⟩

/-- In particular, the tests reach a nonempty S1 output without
assuming any S2 claim or pre-authored typed payload. -/
theorem real_seed_and_keep_already_have_the_actual_S1_inputs :
    (Emit574.emit seedFile 10 = some (Emit574.emittedTape seedFile 10) ∧
      ExactTape seedFile 10 seedCall (Emit574.emittedTape seedFile 10)) ∧
    (Emit574.emit captureFile 10 = some (Emit574.emittedTape captureFile 10) ∧
      ExactTape captureFile 10 captureCall (Emit574.emittedTape captureFile 10)) :=
  ⟨⟨rfl,Emit574.executable_tape_has_every_original_field seed_scope seed_call⟩,
    ⟨rfl,Emit574.executable_tape_has_every_original_field capture_scope capture_call⟩⟩

def writtenLoop : RecBinder :=
  ⟨"loop","n",⟨428,442⟩,"next","loop","n"⟩

def loopTyping : RecTyping :=
  ⟨9,"n",⟨421,424⟩,.intParam,returned 9,rhsType 9,labelKey "next"⟩

theorem loop_int_is_read_at_the_original_bytes :
    WrittenRec captureFile loopTyping ∧
    loopTyping.returnedSlot = 36 ∧ loopTyping.rhsSlot = 37 := by
  refine ⟨⟨⟨⟨410,442⟩,.recursive writtenLoop⟩,writtenLoop,
    rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,by decide,rfl⟩,rfl,rfl⟩
  decide +kernel

theorem seed_and_keep_have_real_unit_and_str_tokens :
    UnitWritten seedFile seedCall ⟨478,480⟩ ∧
    UnitWritten captureFile captureCall ⟨470,472⟩ ∧
    ResultSignatureAt seedFile seedCall 5 "ShowPack" ∧
    ResultSignatureAt captureFile captureCall 7 "Keep" := by
  refine ⟨⟨rfl,rfl,by decide +kernel⟩,⟨rfl,rfl,by decide +kernel⟩,?_,?_⟩
  · exact ⟨⟨⟨191,239⟩,.role "ShowPack" "a" "x" "show_pack" ⟨213,239⟩⟩,
      "a","x",⟨213,239⟩,rfl,rfl,rfl,by decide +kernel⟩
  · exact ⟨⟨⟨321,360⟩,.role "Keep" "a" "x" "keep" ⟨339,360⟩⟩,
      "a","x",⟨339,360⟩,rfl,rfl,rfl,by decide +kernel⟩

theorem enum_origin_and_actual_recursive_return_are_distinct :
    WrittenItem seedFile 10 seedCall (.writtenEnum 0 "seed" "one") ∧
    WrittenItem captureFile 10 captureCall (.earlierReturn 9 "loop" "n" 0) := by
  refine ⟨⟨rfl,rfl,rfl,?_⟩,⟨rfl,rfl,by decide,?_,writtenLoop,rfl,rfl,rfl⟩⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_self

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Positive575
