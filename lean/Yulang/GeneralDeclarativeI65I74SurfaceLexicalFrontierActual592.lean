import Yulang.GeneralDeclarativeI65I74SurfaceTypedLexicalEntry592
import Yulang.GeneralDeclarativeI65I74SurfaceS1MethodRivals573

/-! Three nonvacuous call frontiers. The ambiguous method frontier
remains in original order rather than being filtered to one winner. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Lexical592
open SurfaceA1Goal570.Positive S2

theorem actual_seed_supplies_both_whole_entry_fibers :
    ∃ t p, Emit574.emit seedFile 10 = some t ∧ ExactTape seedFile 10 seedCall t ∧
      Lower576.lower t = some p ∧ ExactPrefix seedFile 10 seedCall t p ∧
      linksTo t 10 .methodRole = [5] ∧ linksTo t 10 .receiverSource = [0] := by
  obtain ⟨t,p,em,tp,lower,typed,_,_⟩ :=
    real_prefix_has_its_ordered_frontier_and_receiver_link seedFile 10 seedCall seed_scope seed_call
  have root := ordered_method_fiber_is_full_written_candidate_frontier tp seed_call
  have item : WrittenItem seedFile 10 seedCall (.writtenEnum 0 "seed" "one") :=
    ⟨rfl,rfl,rfl,by unfold SourceItem; decide⟩
  exact ⟨t,p,em,tp,lower,typed,root,receiver_singleton_for_known_written_item tp seed_call item rfl⟩

theorem actual_keep_uses_the_earlier_binder_not_a_where_fiber :
    ∃ t p, Emit574.emit captureFile 10 = some t ∧ ExactTape captureFile 10 captureCall t ∧
      Lower576.lower t = some p ∧ ExactPrefix captureFile 10 captureCall t p ∧
      linksTo t 10 .methodRole = [7] ∧ linksTo t 10 .receiverSource = [9] ∧
      linksTo t 8 .whereRole = [] ∧ linksTo t 8 .whereBinder = [] := by
  obtain ⟨t,p,em,tp,lower,typed,_,_⟩ :=
    real_prefix_has_its_ordered_frontier_and_receiver_link captureFile 10 captureCall capture_scope capture_call
  have root := ordered_method_fiber_is_full_written_candidate_frontier tp capture_call
  let r : RecBinder := ⟨"loop","n",⟨428,442⟩,"next","loop","n"⟩
  have item : WrittenItem captureFile 10 captureCall (.earlierReturn 9 "loop" "n" 0) :=
    ⟨rfl,rfl,by decide,by unfold SourceItem; decide,r,rfl,rfl,rfl⟩
  exact ⟨t,p,em,tp,lower,typed,root,receiver_singleton_for_known_written_item tp capture_call item rfl,
    where_free_impl_has_no_where_link_at_either_site tp (d := captureImpl3) rfl rfl⟩

theorem real_method_rival_keeps_two_typed_roles_without_a_positive_election :
    (∀ s, ¬ Selects MethodRivals573.fileWithTwoMethodRoles MethodRivals573.actualCall s) ∧
    ∃ t p, Emit574.emit MethodRivals573.fileWithTwoMethodRoles 11 = some t ∧
      Lower576.lower t = some p ∧ p.call.rootRole = none ∧
      p.call.writtenRoles = [(5,"ShowPack"),(9,"Spare")] ∧ linksTo t 11 .methodRole = [5,9] := by
  obtain ⟨sc,ca,roster⟩ := MethodRivals573.both_written_roles_are_in_scope_before_selection
  obtain ⟨t,p,em,tp,lower,typed,fib,_⟩ :=
    real_prefix_has_its_ordered_frontier_and_receiver_link _ _ _ sc ca
  have names := typed.exactOccurrence.allWrittenRoleCandidates.trans roster
  have no : p.call.rootRole = none := by
    cases h : p.call.rootRole with
    | none => rfl
    | some x =>
      have yes := (typed.exactOccurrence.uniqueRootRole x.1 x.2).mp h
      unfold RootRole at yes
      rw [roster] at yes
      have bad : ([(9,"Spare")] : List (Nat × String)) = [] := (List.cons.inj yes).2
      cases bad
  exact ⟨MethodRivals573.the_reference_positive_selection_has_no_choice_here,t,p,em,lower,no,
    names,by rw [fib,names]; rfl⟩

end Lexical592
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
