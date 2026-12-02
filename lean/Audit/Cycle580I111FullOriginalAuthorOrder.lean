import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereCompleteOffer580
import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereActualFrames580

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579
open SurfaceA1Goal570.Positive SeedReplay580 CompleteOffer580 Authors580 MethodRivals573 RawHandoff578
open InputCoordinates475 (StampedRead FirstIs rawAt)
open GeneralDeclarativeInlineTrace331 (Read)

theorem actual_seed_full_author_table_is_not_a_singleton_surrogate :
    ∃ (t : Tape) (p : TypedPrefix) (s : Stage) (es : ExactStage seedFile 10 seedCall p s),
      Emit574.emit seedFile 10 = some t ∧ ExactTape seedFile 10 seedCall t ∧
      Lower576.lower t = some p ∧ Lower578.lower t = some s ∧
      read t = some [seedReceipt] ∧ readEnumOperand p = some actualEnum ∧
      let problem := pendingProblem p s 5 seedReceipt
      let authors := atChild p s 5 seedReceipt (fun a m => (es.exactEquationSources a m).1)
      let whole := authors.map stamp
      whole.map (fun a => (a.raw,a.author,a.row.left)) = [(0,0,42),(1,1,43),(2,2,37)] ∧
      FirstIs 43 whole (enumOffer actualEnum) ∧
      Read ⟨(rawAt problem).normal,whole.map StampedRead.row⟩ .actual
        (.variable 43) (.nominal (key 0) []) [] := by
  obtain ⟨t,p,s,es,em,ht,lp,ls,rt,it,_⟩ :=
    actual_seed_supplies_pending_child_and_ordinary_offer_but_not_c561
  have readback : atStages p s = some [seedReceipt] := by
    simpa [read,lp,ls] using rt
  have te : t = Seed577.tape := Option.some.inj (em.symm.trans Seed577.seed_uses_actual_S1_and_S2.1)
  have same : p = Seed577.typedPrefix :=
    Option.some.inj (lp.symm.trans (te ▸ Seed577.seed_uses_actual_S1_and_S2.2.2.1))
  obtain ⟨first,readable⟩ :=
    enum_offer_is_first_on_the_complete_original_author_sequence (i := 5)
      ht lp es readback List.mem_cons_self it
  refine ⟨t,p,s,es,em,ht,lp,ls,rt,it,?_,first,readable⟩
  rw [entire_order_uses_both_physical_coordinates es 5 seedReceipt,same]
  rfl

theorem two_written_method_roles_keep_lexical_read_without_legacy_root_choice :
    ∃ t p s, Emit574.emit fileWithTwoMethodRoles 11 = some t ∧ ExactTape fileWithTwoMethodRoles 11 actualCall t ∧
      Lower576.lower t = some p ∧ Lower578.lower t = some s ∧
      read t = some [{seedReceipt with receiverSlot := 46,pointSlot := 47,childPath := [11,0]}] ∧
      withWrittenRoot p s = none := by
  have sc := both_written_roles_are_in_scope_before_selection.1
  have hc := both_written_roles_are_in_scope_before_selection.2.1
  let t := Emit574.emittedTape fileWithTwoMethodRoles 11
  have ht := Emit574.executable_tape_has_every_original_field sc hc
  obtain ⟨p,s,lp,ep,ls,_⟩ := Lower578.exact_lower_of_source sc hc ht
  have no : ∀ i n, ¬ RootRole fileWithTwoMethodRoles actualCall i n := by
    intro i n role
    have len := congrArg List.length role
    change 2 = 1 at len
    omega
  exact ⟨t,p,s,rfl,ht,lp,ls,method_ambiguity_does_not_erase_the_written_where,
    no_old_root_choice ep no s⟩

theorem changing_seed_author_index_to_recursive_rhs_fails :
    InputCoordinates475.recoverOldStamp478
       Seed577.typedPrefix.equations Seed577.typedPrefix.equations ⟨1,2⟩ = none := rfl

#print axioms CompleteOffer580.entire_order_uses_both_physical_coordinates
#print axioms CompleteOffer580.enum_offer_is_first_on_the_complete_original_author_sequence
#print axioms CompleteOffer580.authored_rows_equal_raw_rows
#print axioms CompleteOffer580.whole_positional_replay_is_exact
#print axioms actual_seed_full_author_table_is_not_a_singleton_surrogate
#print axioms two_written_method_roles_keep_lexical_read_without_legacy_root_choice
#print axioms changing_seed_author_index_to_recursive_rhs_fails

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579
