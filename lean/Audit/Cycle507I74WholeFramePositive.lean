import Yulang.GeneralDeclarativeI65I74WholeFramePositive507
import Yulang.GeneralDeclarativeI65I74StreamingOriginalMixedRoster506
import Yulang.GeneralDeclarativeI65I74G06MixedFrameFixture500

set_option maxHeartbeats 55000000

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498.WholeFrameAudit507
open Fixture500
open GeneralDeclarativeI65 (AuthoredBodyFrame393 B6OccurrenceAtlas401 Request frameWhereKids400)
open CandidateTape485 (OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open RetainedFull445 (FullProblem liftProblem)
open Checker408 (Problem)
open SourceSupport502

def whereOnlyGapRaw507 : Option Problem := do
  let p ← buildExample500 .none
  let core := p.state.core
  let current := core.current
  let ordinary := current.ordinary
  let s : GeneralDeclarativeI65.State :=
    { core with current := { current with ordinary := {ordinary with normal :=
      {ordinary.normal with intervals := ordinary.normal.intervals.erase (2,5)}}}}
  let atlas : B6OccurrenceAtlas401 s := ⟨fun _ _ _ _ => none⟩
  pure ⟨⟨s,atlas⟩,p.root⟩

def whereOnlyGap507 : FullProblem :=
  liftProblem (whereOnlyGapRaw507.get (by decide +kernel))

def whereOnlyGapFrame507 : AuthoredBodyFrame393 whereOnlyGap507.old.state.core whereOnlyGap507.old.root := by
  have cell : OriginalRosterCell485 whereOnlyGap507 0 (0,declaration500) :=
    (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel)
  exact ⟨0,declaration500,cell.2.2,List.mem_of_getElem? cell.1,
    (frame500 .none).placement,capture500⟩

def whereOnlyGapSite507 : G06OriginalSite498 whereOnlyGap507 :=
  (readG06OriginalLocation498 whereOnlyGap507 whereOnlyGapFrame507 originalSixth498).get (by decide +kernel)

def summary507 (rs : List WhereTapeEntry507) : List (Nat × Nat × List Nat × Nat) :=
  rs.map fun x => (x.index,x.child.demand.role,x.child.occurrence,x.wires.length)

theorem actual_mixed_frame_reads_both_original_roles_without_sorting507 :
    ((findWholeOriginalWhereTape507 (frame500 .none)).map summary507) = some
      [(0,7,[61,89,0],1),(1,8,[61,89,1],2)] ∧
    (findWholeFramePositive507 (frame500 .none)).isSome = true := by
  decide +kernel

theorem only_second_where_clause_loses_lexical_support_without_breaking_head507 :
    let f := whereOnlyGapFrame507
    let s := whereOnlyGap507.old.state.core
    let tab := originalIndexedBoundTable506 s.current.ordinary
    (findHeadsAtFixedCapture507 s f.input whereOnlyGap507.old.root.demand.arguments f.decl.head).isSome = true ∧
    (findWhereTapeEntryOn507 f tab (firstClause498,0)).isSome = true ∧
    (findWhereTapeEntryOn507 f tab (secondClause498,1)).isSome = false ∧
    (findWholeFramePositive507 f).isSome = false ∧
    (findDeclaredCorrelationAtOriginalFrame507 whereOnlyGapSite507).isSome = false := by
  decide +kernel

theorem where_tape_does_not_replace_the_fixed_head_capture507 :
    (findWholeOriginalWhereTape507 (frame500 .bind)).isSome = true ∧
    (streamOriginalMixedRoster506 (example500 .bind) 0 0 declaration500).isSome = true ∧
    (findWholeFramePositive507 (frame500 .bind)).isSome = false := by
  decide +kernel

#print axioms successful_ordered_mapM_keeps_getElem_and_length507
#print axioms exact_frame_child_at_every_original_clause507
#print axioms found_whole_where_tape_keeps_the_ordered_child_and_check507
#print axioms whole_where_tape_is_exact_for_every_ordered_original_clause507
#print axioms whole_where_tape_preserves_each_clause_in_any_one_old_model507
#print axioms whole_positive_at_fixed_frame_is_exactly_old_head_and_all_where_inputs507
#print axioms entire_fixed_positive_frame_has_meaning_in_each_one_old_fit507
#print axioms whole_fixed_positive_supplies_old_site_after_literal_binder_check507
#print axioms actual_mixed_frame_reads_both_original_roles_without_sorting507
#print axioms only_second_where_clause_loses_lexical_support_without_breaking_head507
#print axioms where_tape_does_not_replace_the_fixed_head_capture507

end Yulang.GeneralDeclarativeI65.I72.G06Scope498.WholeFrameAudit507
