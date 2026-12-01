import Yulang.GeneralDeclarativeI65I74G10MixedHeadProducer524
import Yulang.GeneralDeclarativeI65I74G10ObservableMarks524

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CandidateTape485
open MergedAmbiguity522
open GeneralDeclarations (Declaration)

theorem the_mixed_head_compiler_is_defined_iff_the_same_checked_frame_has_an_independent_grouped_input524
    {p : FullProblem} (s : SourceLedger502 p) (f : PlainFrameInput524 p)
    (i raw : Nat) (d : Declaration) :
    (synthesizeGroupedCandidate524 s f i raw d).isSome = true ↔
      ∃ g : GroupedG09Match522 s i raw d, g.frame = f.frame := by
  constructor
  · intro yes
    obtain ⟨g,found⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp found
    exact ⟨g,(a_finite_grouped_input_reads_the_exact_original_frame_and_every_written_report522 ran).1⟩
  · rintro ⟨g,same⟩
    have entry : f = ⟨g.frame,g.ready⟩ := by
      cases f
      simp only at same
      cases same
      rfl
    rw [entry]
    exact every_independent_complete_grouped_input_checks_without_supplied_packet_numbers524 g

theorem a_finite_mixed_catalogue_reads_a_candidate_iff_an_independent_ready_original_frame_is_in_scope524
    {p : FullProblem} (s : SourceLedger502 p) (frames : List (PlainFrameInput524 p))
    (i raw : Nat) (d : Declaration) (site : OriginalRosterCell485 p i (raw,d)) :
    (readFromMixedFrameCatalogue524 s frames i raw d site).isSome = true ↔
      ∃ (f : PlainFrameInput524 p), f ∈ frames ∧
        ∃ g : GroupedG09Match522 s i raw d, g.frame = f.frame := by
  have mapSome {α β : Type} (f : α → β) (x : Option α) : (x.map f).isSome = x.isSome := by
    cases x <;> rfl
  simp only [readFromMixedFrameCatalogue524,mapSome,List.isSome_findSome?,List.any_eq_true,
    the_mixed_head_compiler_is_defined_iff_the_same_checked_frame_has_an_independent_grouped_input524]

theorem same_mixed_frame_inventory_preserves_all_g10_head_observations524
    {p : FullProblem} (s : SourceLedger502 p) {left right : List (PlainFrameInput524 p)}
    (same : ∀ f, f ∈ left ↔ f ∈ right) :
    SameG10LocalMarks524 (readFromMixedFrameCatalogue524 s left) (readFromMixedFrameCatalogue524 s right) := by
  intro i raw d seat
  have present : (readFromMixedFrameCatalogue524 s left i raw d seat).isSome =
      (readFromMixedFrameCatalogue524 s right i raw d seat).isSome := by
    apply Bool.eq_iff_iff.mpr
    simp only [a_finite_mixed_catalogue_reads_a_candidate_iff_an_independent_ready_original_frame_is_in_scope524,same]
  unfold readFromMixedFrameCatalogue524 at present ⊢
  cases l : left.findSome? (fun f => synthesizeGroupedCandidate524 s f i raw d) <;>
    cases r : right.findSome? (fun f => synthesizeGroupedCandidate524 s f i raw d) <;>
    simp [l,r] at present ⊢ <;> rfl

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
