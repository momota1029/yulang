import Yulang.GeneralDeclarativeI65I74G21MixedAuthoredCompiler541

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Model Fits)

def ExactAuthoredCompilation541 (s : State) (pairs : AuthoredRowPairs540) : Prop :=
  ∀ m : Model, RowArgPairsHold540 m pairs ↔ AuthoredViewAgreement540 m.assignment s.current.visible

theorem every_successful_mixed_literal_compilation_has_the_actual_old_semantics541
    {s : State} {ps} (ok : compileMixedLiteralAuthoredVisible541 s.current.visible = some ps) :
    ExactAuthoredCompilation541 s ps :=
  mixed_literal_visible_list_compilation_is_exact_for_all_same_slot_observations541 ok

theorem an_exact_authored_compilation_preserves_the_entire_old_assignment_forward541
    {s : State} {ps} (exactViews : ExactAuthoredCompilation541 s ps)
    {m : Model} (fit : Fits s m) : Fits (appendAuthoredRowsToOrdinary540 s ps) m := by
  have coh := an_actual_view_table_enforces_same_place_pair_agreement540 m.assignment _ m.authoredValues fit.1.2
  have rows := (exactViews m).mpr coh
  have extra := (compiled_native_row_equality_is_exactly_both_ordinary_inclusions540 m ps).mp rows
  refine ⟨⟨⟨⟨?_,fit.1.1.1.2⟩,fit.1.1.2⟩,?_⟩,fit.2⟩
  · intro a h
    change a ∈ authoredNormalAtoms540 s ++ emitAuthoredRows540 ps at h
    rcases List.mem_append.mp h with left|right
    · exact fit.1.1.1.1 a left
    · exact extra a right
  · intro _ impossible
    cases impossible

theorem every_fit_of_an_exact_authored_compilation_can_restore_original_views_and_native_syntax541
    {s : State} {ps} (exactViews : ExactAuthoredCompilation541 s ps)
    {m : Model} (fit : Fits (appendAuthoredRowsToOrdinary540 s ps) m) :
    Fits s (restoreOriginalAuthoredViews540 s m) ∧
      (restoreOriginalAuthoredViews540 s m).assignment = m.assignment ∧
      (restoreOriginalAuthoredViews540 s m).nativeSyntax = m.nativeSyntax := by
  have rows := (compiled_native_row_equality_is_exactly_both_ordinary_inclusions540 m ps).mpr
    (fun a member => fit.1.1.1.1 a (List.mem_append_right _ member))
  have agrees := (exactViews m).mp rows
  refine ⟨⟨⟨⟨⟨?_,fit.1.1.1.2⟩,fit.1.1.2⟩,?_⟩,fit.2⟩,rfl,rfl⟩
  · exact fun a h => fit.1.1.1.1 a (List.mem_append_left _ h)
  · intro a h
    have seen := canonical_first_authored_reader_sees_every_view_when_same_place_pairs_agree540 agrees a h
    obtain ⟨view,found,tag,name,args⟩ := seen
    exact ⟨view,by simp [restoreOriginalAuthoredViews540,found],tag,name,args⟩

theorem exact_authored_compilation_has_an_old_model_iff_the_original_source_does541
    {s : State} {ps} (exactViews : ExactAuthoredCompilation541 s ps) :
    (∃ m, Fits (appendAuthoredRowsToOrdinary540 s ps) m) ↔ ∃ m, Fits s m := by
  constructor
  · rintro ⟨m,fit⟩
    exact ⟨restoreOriginalAuthoredViews540 s m,
      (every_fit_of_an_exact_authored_compilation_can_restore_original_views_and_native_syntax541 exactViews fit).1⟩
  · rintro ⟨m,fit⟩
    exact ⟨m,an_exact_authored_compilation_preserves_the_entire_old_assignment_forward541 exactViews fit⟩

end Yulang.G21OriginalKind535
