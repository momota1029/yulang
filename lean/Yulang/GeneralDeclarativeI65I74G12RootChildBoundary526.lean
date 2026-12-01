import Yulang.GeneralDeclarativeI65I74G12TapeOrdinals526
import Yulang.GeneralDeclarativeI65I74G12WherePostfit526

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522 (G09OriginalReader522)
open OriginalElection524
open CandidateTape485
open ResidualScope508
open GeneralDeclarativeI65 (frameWhereKids400)

theorem after_original_election_the_report_prefix_cannot_be_filled_by_where_children526
    {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s}
    {gate : Option PreElection485} {frames : List (PhysicalOriginalFrame509 p)} {r : Checker408.Result}
    (found : ExactOriginalAuthoredWhere526 read gate frames r) :
    ∃ (chosen : Seat524) (f : SelectedOutputFrame526 read chosen)
      (kids : BuiltForest509 (originalWhereSource526 frames) (frameWhereKids400 f.frame)),
      ExactG10Winner524 read gate chosen ∧
      ExactAuthoredOutputTape526 f.frame (r.writes.take p.old.root.demand.outputs.length) ∧
      r.writes.drop p.old.root.demand.outputs.length = exactForestWrites508 kids.2 := by
  obtain ⟨_,_,_,chosen,f,writes,kids,elect,source,_,rfl⟩ := found
  have len := exact_output_tape_preserves_its_full_original_length526 source
  refine ⟨chosen,f,kids,elect,?_,?_⟩
  · change ExactAuthoredOutputTape526 f.frame ((writes ++ exactForestWrites508 kids.2).take _)
    rwa [←len,List.take_left]
  · change (writes ++ exactForestWrites508 kids.2).drop _ = _
    rw [←len,List.drop_left]

theorem root_ordinal_still_reads_its_own_declaration_even_in_a_complete_original_where_report526
    {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s}
    {gate : Option PreElection485} {frames : List (PhysicalOriginalFrame509 p)} {r : Checker408.Result}
    (found : ExactOriginalAuthoredWhere526 read gate frames r) (i : Fin p.old.root.demand.outputs.length) :
    ∃ (chosen : Seat524) (f : SelectedOutputFrame526 read chosen) (slot : AuthoredOutputSlot526 f.frame i),
      r.writes[i.val]? = some slot.wire := by
  obtain ⟨_,_,_,chosen,f,writes,kids,_,source,_,rfl⟩ := found
  obtain ⟨slot,here⟩ := each_list_number_is_the_exact_original_wire_of_that_number526 source i
  refine ⟨chosen,f,slot,?_⟩
  change (writes ++ exactForestWrites508 kids.2)[i.val]? = _
  rw [List.getElem?_append_left (by rw [exact_output_tape_preserves_its_full_original_length526 source]; exact i.isLt)]
  exact here

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526
