import Yulang.GeneralDeclarativeI65I74SurfaceS1Emitter574
import Yulang.GeneralDeclarativeI65I74SurfaceS1SeedExact573
import Yulang.GeneralDeclarativeI65I74SurfaceS1Positive573
import Yulang.GeneralDeclarativeI65I74SurfaceS1Canonical573
import Yulang.GeneralDeclarativeI65I74SurfaceS1MethodRivals573

set_option maxRecDepth 14000
set_option maxHeartbeats 10000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Emit574
open SurfaceA1Goal570.Positive Positive573 Probe573 ProbeExact573 Canonical573 MethodRivals573

theorem actual_seed_uses_the_general_emitter :
    emit seedFile 10 = some seedTapeProbe := by
  show some (emittedTape seedFile 10) = some seedTapeProbe
  exact congrArg some (exact_tape_unique
    (executable_tape_has_every_original_field seed_scope seed_call)
    the_hand_addressed_seed_tape_satisfies_every_output_field)

theorem generated_rivals_before_typechecking :
    (⟨11,.methodRole,5⟩ : Link) ∈ (emittedTape fileWithTwoMethodRoles 11).links ∧
    (⟨11,.methodRole,9⟩ : Link) ∈ (emittedTape fileWithTwoMethodRoles 11).links :=
  both_method_role_references_must_be_retained _
    (executable_tape_has_every_original_field both_written_roles_are_in_scope_before_selection.1
      both_written_roles_are_in_scope_before_selection.2.1)

theorem general_emitter_certifies_five_original_inputs :
    ExactTape seedFile 10 seedCall (emittedTape seedFile 10) ∧
    ExactTape captureFile 10 captureCall (emittedTape captureFile 10) ∧
    ExactTape dupFile 11 dupCall (emittedTape dupFile 11) ∧
    ExactTape utfFile 10 utfCall (emittedTape utfFile 10) ∧
    ExactTape interpolatedFile 10 seedCall (emittedTape interpolatedFile 10) :=
  ⟨executable_tape_has_every_original_field seed_scope seed_call,
    executable_tape_has_every_original_field capture_scope capture_call,
    executable_tape_has_every_original_field duplicate_input_keeps_both_original_seats.1
      duplicate_input_keeps_both_original_seats.2.1,
    executable_tape_has_every_original_field utf8_input_has_real_call_and_multibyte_rhs.1
      utf8_input_has_real_call_and_multibyte_rhs.2.1,
    executable_tape_has_every_original_field interpolation_bytes_are_in_the_same_fixed_domain.1
      interpolation_bytes_are_in_the_same_fixed_domain.2.1⟩

def noFinalLF : File :=
  {seedFile with text := "enum seed = one\nenum stone = pebble\n\nrole ShowAtom 'a:\n    our x.show_atom: () -> str\nimpl ShowAtom seed:\n    our x.show_atom u = \"seed\"\nimpl ShowAtom stone:\n    our x.show_atom u = \"stone\"\n\nrole ShowPack 'a:\n    our x.show_pack: () -> str\nimpl ShowPack (list 'a):\n    where 'a: ShowAtom\n    our xs.show_pack u = \"pack\"\n\nrole Keep 'a:\n    our x.keep: () -> str\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [seed::one].show_pack ()"}

theorem no_final_lf_still_has_the_original_scope_and_call :
    SyntaxScope noFinalLF ∧ CallAt noFinalLF 10 seedCall :=
  ⟨by decide +kernel,rfl⟩

/-- No synthetic terminal newline or gap elision. Both endpoint gaps are
rows even when their exact byte slices are empty. -/
theorem generated_empty_endpoint_gaps_are_preserved :
    let t := emittedTape noFinalLF 10
    t.gaps[0]? = some [] ∧ t.gaps[11]? = some [] ∧ t.byteLength = 480 ∧
      ExactTape noFinalLF 10 seedCall t := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
    executable_tape_has_every_original_field no_final_lf_still_has_the_original_scope_and_call.1
      no_final_lf_still_has_the_original_scope_and_call.2⟩

#check frozen_surface_S1_goal
#check apply_the_exact_S1_goal_to_five_real_inputs frozen_surface_S1_goal
#check a_rival_method_source_reaches_the_frozen_goal frozen_surface_S1_goal
#print axioms top_catalog_exact
#print axioms child_catalog_order
#print axioms child_catalog_exact
#print axioms registry_catalog_lookup
#print axioms original_link_decision_exact
#print axioms original_link_indices
#print axioms link_catalog_order
#print axioms link_catalog_exact
#print axioms gap_catalog_length
#print axioms gap_catalog_reads_exact_bytes
#print axioms ordered_cuts_of_syntax
#print axioms whole_bytes_from_faithful_gaps
#print axioms Decoder574.read_statement_from_top_and_child_catalog
#print axioms Decoder574.read_whole_syntax_from_top_and_child_catalog
#print axioms emitted_tape_reads_original_statement
#print axioms emitted_tape_reads_actual_call
#print axioms executable_tape_has_every_original_field
#print axioms frozen_surface_S1_goal
#print axioms actual_seed_uses_the_general_emitter
#print axioms general_emitter_certifies_five_original_inputs
#print axioms generated_rivals_before_typechecking
#print axioms no_final_lf_still_has_the_original_scope_and_call
#print axioms generated_empty_endpoint_gaps_are_preserved

#eval let t := emittedTape seedFile 10
  (t.byteLength,t.rebuildBytes.length,t.rebuildStatements.map List.length,t.children.length,
    t.registry,t.links.length,t.gaps.length,t.callOwner)
#eval (emittedTape dupFile 11).registry
#eval let t := emittedTape noFinalLF 10
  (t.byteLength,t.gaps[0]?.map List.length,t.gaps[11]?.map List.length)
#eval let t := emittedTape fileWithTwoMethodRoles 11
  (t.links.filter fun a => a.owner == t.callOwner && decide (a.site = .methodRole)).map Link.target

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Emit574
