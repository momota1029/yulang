import Yulang.GeneralDeclarativeI65I74SurfaceS2Coherence576
import Yulang.GeneralDeclarativeI65I74SurfaceS2ThirdExact575
import Yulang.GeneralDeclarativeI65I74SurfaceS2Guards575

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.AuditLower576
open SurfaceA1Goal570.Positive MethodRivals573 Positive575 Third575
open Lower576

private structure Observation where
  unit : Span
  item : ItemOrigin
  roles : List (Nat × String)
  root : Option (Nat × String)
  recs : List (Nat × Span × Nat × Nat)
  equations : Nat
  intervals : List (Nat × Nat)
  deriving DecidableEq, Repr

private def summary (p : TypedPrefix) : Observation :=
  ⟨p.call.unitSpan,p.call.item,p.call.writtenRoles,p.call.rootRole,
   p.recs.map (fun x => (x.owner,x.annotation,x.returnedSlot,x.rhsSlot)),
   p.equations.length,p.intervals⟩

private def observed (f : File) (q : Nat) : Option Observation :=
  (lower (Emit574.emittedTape f q)).map summary

private theorem observed_by_exact_source {f : File} {q : Nat} {c : Call}
    (sc : SyntaxScope f) (hc : CallAt f q c) :
    observed f q = ((Items576.itemOrigin f q c).map (fromOrigin f q c)).map summary := by
  unfold observed
  rw [Coherence576.lower_exact_tape_read_formula (Emit574.executable_tape_has_every_original_field sc hc)]

/-- Apply the new theorem to all the earlier actual readback premises. -/
theorem three_real_inputs_use_the_proved_frozen_goal :
    ∃ l, Reaches l seedFile 10 seedCall ∧ Reaches l captureFile 10 captureCall ∧
      Reaches l fileWithTwoMethodRoles 11 actualCall :=
  real_inputs_use_the_same_frozen_S2_goal frozen_surface_S2_goal

/-- The same computable lowerer reaches the recursive where input,
even though the original positive election judgment is unavailable. -/
theorem actual_third_reaches_the_new_lowerer_without_election :
    Reaches lower thirdFile 10 thirdCall ∧ ∀ s : Election, ¬ Selects thirdFile thirdCall s := by
  have hs := third_has_actual_syntax_and_call
  let t := Emit574.emittedTape thirdFile 10
  have ht : ExactTape thirdFile 10 thirdCall t :=
    Emit574.executable_tape_has_every_original_field hs.1 hs.2
  obtain ⟨p,hl,hx⟩ := lower_of_exact_source hs.1 hs.2 ht
  exact ⟨⟨t,p,rfl,ht,hl,hx⟩,the_same_S2_prefix_needs_no_positive_source_selection⟩

theorem executable_seed_output :
    observed seedFile 10 = some
      ⟨⟨478,480⟩,.writtenEnum 0 "seed" "one",[(5,"ShowPack")],some (5,"ShowPack"),
        [(9,⟨421,424⟩,36,37)],3,[(37,36)]⟩ := by
  rw [observed_by_exact_source seed_scope seed_call]
  decide +kernel

theorem executable_keep_output :
    observed captureFile 10 = some
      ⟨⟨470,472⟩,.earlierReturn 9 "loop" "n" 0,[(7,"Keep")],some (7,"Keep"),
        [(9,⟨421,424⟩,36,37)],2,[(37,36),(36,43),(43,36)]⟩ := by
  rw [observed_by_exact_source capture_scope capture_call]
  decide +kernel

theorem executable_third_output :
    observed thirdFile 10 = some
      ⟨⟨475,477⟩,.earlierReturn 9 "loop" "n" 0,[(5,"ShowPack")],some (5,"ShowPack"),
        [(9,⟨421,424⟩,36,37)],2,[(37,36),(36,43),(43,36)]⟩ := by
  rw [observed_by_exact_source third_has_actual_syntax_and_call.1 third_has_actual_syntax_and_call.2]
  decide +kernel

theorem executable_rival_output_keeps_both_roles :
    observed fileWithTwoMethodRoles 11 = some
      ⟨⟨525,527⟩,.writtenEnum 0 "seed" "one",[(5,"ShowPack"),(9,"Spare")],none,
        [(10,⟨468,471⟩,40,41)],3,[(41,40)]⟩ := by
  rw [observed_by_exact_source both_written_roles_are_in_scope_before_selection.1 both_written_roles_are_in_scope_before_selection.2.1]
  decide +kernel

/-- Not an actual call: sending the tape at the recursive row
must not manufacture a call prefix. -/
theorem recursive_row_is_not_a_call :
    (lower (Emit574.emittedTape seedFile 9)).isNone = true := by
  decide +kernel

-- Run the actual emitter and lowerer as programs, not just the reduced theorem.
#eval (observed seedFile 10, observed captureFile 10)
#eval (observed thirdFile 10, observed fileWithTwoMethodRoles 11)

#print axioms Coherence576.written_enum_owner_unique
#print axioms Coherence576.written_recursive_owner_unique
#print axioms Coherence576.actual_item_origin_unique
#print axioms Coherence576.computed_item_origin_is_the_only_original_one
#print axioms Coherence576.lower_exact_tape_read_formula
#print axioms Items576.itemCatalog_exact
#print axioms Items576.actual_item_exists
#print axioms Items576.itemOrigin_exact
#print axioms Items576.methodRole_written_row
#print axioms Items576.written_method_signatures
#print axioms Items576.uniqueWrittenRole_iff
#print axioms lower
#print axioms source_callTyping_exact
#print axioms original_prefix_exact
#print axioms lower_of_exact_source
#print axioms frozen_surface_S2_goal
#print axioms three_real_inputs_use_the_proved_frozen_goal
#print axioms actual_third_reaches_the_new_lowerer_without_election
#print axioms executable_seed_output
#print axioms executable_keep_output
#print axioms executable_third_output
#print axioms executable_rival_output_keeps_both_roles
#print axioms recursive_row_is_not_a_call

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.AuditLower576
