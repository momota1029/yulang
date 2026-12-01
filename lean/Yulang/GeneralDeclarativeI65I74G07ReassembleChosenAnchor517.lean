import Yulang.GeneralDeclarativeI65I74G07ChosenInput517

set_option maxHeartbeats 22000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

mutual
theorem rebuild_the_whole_original_anchor_tree_from_winner_and_body_slots517
    {p q d} (source : SeparateChosenInputs517 p) (t : OriginalSelectedTree508 p q d)
    (supplied : ∀ row ∈ originalEventPreorder509 t, ReadsChosenPhysicalSlot517 source row) :
    ∃ fresh : OriginalSelectedTree508 p q d,
      fresh.frame = t.frame ∧ exactTreeWrites508 fresh = exactTreeWrites508 t ∧
      ∀ row ∈ originalEventPreorder509 fresh, ReadsSeparateOriginalInputs517 source.asSplit row := by
  cases t with
  | node e choice kids =>
    obtain ⟨now,head⟩ :=
      a_single_actual_winner_input_and_body_slot_produces_an_exact_event_with_fresh_roster517
        source ⟨q,e,choice⟩ (supplied _ List.mem_cons_self)
    obtain ⟨children,unchanged,found⟩ := rebuild_the_ordered_where_forest_from_actual_winner_and_body_slots517
      source kids (fun row hit => supplied row (List.mem_cons_of_mem _ hit))
    refine ⟨.node e now children,rfl,?_,?_⟩
    · simp only [exactTreeWrites508,unchanged]
    · intro row hit
      rcases List.mem_cons.mp hit with rfl | later
      · exact head
      · exact found row later

theorem rebuild_the_ordered_where_forest_from_actual_winner_and_body_slots517
    {p qs ds} (source : SeparateChosenInputs517 p) (f : OriginalSelectedForest508 p qs ds)
    (supplied : ∀ row ∈ originalForestEventPreorder509 f, ReadsChosenPhysicalSlot517 source row) :
    ∃ fresh : OriginalSelectedForest508 p qs ds,
      exactForestWrites508 fresh = exactForestWrites508 f ∧
      ∀ row ∈ originalForestEventPreorder509 fresh, ReadsSeparateOriginalInputs517 source.asSplit row := by
  cases f with
  | nil => exact ⟨.nil,rfl,fun _ hit => False.elim (List.not_mem_nil hit)⟩
  | cons head tail =>
    obtain ⟨a,_,aw,ar⟩ := rebuild_the_whole_original_anchor_tree_from_winner_and_body_slots517
      source head (fun row hit => supplied row (List.mem_append_left _ hit))
    obtain ⟨b,bw,br⟩ := rebuild_the_ordered_where_forest_from_actual_winner_and_body_slots517
      source tail (fun row hit => supplied row (List.mem_append_right _ hit))
    refine ⟨.cons a b,?_,?_⟩
    · simp only [exactForestWrites508,aw,bw]
    · intro row hit
      rcases List.mem_append.mp hit with first | rest
      · exact ar row first
      · exact br row rest
end

theorem rebuilt_rosters_keep_the_exact_whole_report_and_match_the_split_cell_reader517
    {p s k lo hi uKey r} (a : OriginalSelectedWriteAnchor515 (p:=p) s k lo hi uKey r)
    (source : SeparateChosenInputs517 p)
    (slots : ∀ row ∈ originalEventPreorder509 a.tree, ReadsChosenPhysicalSlot517 source row) :
    ∃ same : OriginalSelectedWriteAnchor515 s k lo hi uKey r,
      same.site = a.site ∧ same.dict = a.dict ∧
      (∀ row ∈ originalEventPreorder509 (restoreFiniteOriginalReportAnchor516 same).tree,
        SourceCellReadAtAnOriginalSlot516 (readFromSeparateInputs517 source.asSplit) row) := by
  obtain ⟨new,sameFrame,sameWrites,canRead⟩ :=
    rebuild_the_whole_original_anchor_tree_from_winner_and_body_slots517 source a.tree slots
  let rep : OriginalSelectedWriteAnchor515 s k lo hi uKey r :=
    { a with
      tree := new
      frame := sameFrame.trans a.frame
      originalWrites := a.originalWrites.trans sameWrites.symm }
  exact ⟨rep,rfl,rfl,same_source_slots_for_one_original_anchor_cover_all_its_normalized_cells517
    rep source.asSplit canRead⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
