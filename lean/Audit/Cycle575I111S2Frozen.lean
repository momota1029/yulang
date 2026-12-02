import Yulang.GeneralDeclarativeI65I74SurfaceS2Positive575

set_option maxRecDepth 14000
set_option maxHeartbeats 10000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Frozen575
open SurfaceA1Goal570.Positive Positive575

/- The third I-111 file byte-for-byte as in the verified C574 audit,
without a dependency from the language library to an audit module. -/
def thirdCall : Call := {captureCall with method := "show_pack", site := ⟨456,477⟩}

def thirdFile : File :=
  ⟨"enum seed = one\nenum stone = pebble\n\nrole ShowAtom 'a:\n    our x.show_atom: () -> str\nimpl ShowAtom seed:\n    our x.show_atom u = \"seed\"\nimpl ShowAtom stone:\n    our x.show_atom u = \"stone\"\n\nrole ShowPack 'a:\n    our x.show_pack: () -> str\nimpl ShowPack (list 'a):\n    where 'a: ShowAtom\n    our xs.show_pack u = \"pack\"\n\nrole Keep 'a:\n    our x.keep: () -> str\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [loop 0].show_pack ()\n",
    captureFile.statements.take 10 ++ [⟨⟨444,477⟩,.invocation thirdCall⟩]⟩

theorem third_has_actual_syntax_and_call :
    SyntaxScope thirdFile ∧ CallAt thirdFile 10 thirdCall :=
  ⟨by decide +kernel,rfl⟩

theorem the_unsettled_third_file_uses_the_exact_S2_inputs (fixed : SurfaceS2Goal575) :
    ∃ lower, Reaches lower thirdFile 10 thirdCall := by
  obtain ⟨lower,h⟩ := fixed
  exact ⟨lower,h _ _ _ third_has_actual_syntax_and_call.1 third_has_actual_syntax_and_call.2⟩

#check SurfaceS2Goal575
#check real_inputs_use_the_same_frozen_S2_goal
#check the_unsettled_third_file_uses_the_exact_S2_inputs
#print axioms SurfaceS2Goal575
#print axioms ExactPrefix
#print axioms ExactCallTyping
#print axioms real_inputs_use_the_same_frozen_S2_goal
#print axioms real_seed_and_keep_already_have_the_actual_S1_inputs
#print axioms loop_int_is_read_at_the_original_bytes
#print axioms seed_and_keep_have_real_unit_and_str_tokens
#print axioms enum_origin_and_actual_recursive_return_are_distinct
#print axioms third_has_actual_syntax_and_call
#print axioms the_unsettled_third_file_uses_the_exact_S2_inputs

#eval ((intAnnotationSpan ⟨⟨410,442⟩,.recursive writtenLoop⟩ writtenLoop),
  loopTyping.returnedSlot,loopTyping.rhsSlot,
  suffixSpan seedCall.site 2,suffixSpan captureCall.site 2)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Frozen575
