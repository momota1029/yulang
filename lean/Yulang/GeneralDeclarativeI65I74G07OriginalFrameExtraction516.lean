import Yulang.GeneralDeclarativeI65I74G07SelectedReportCoverage516
import Yulang.GeneralDeclarativeI65I74G07ReplayOriginalFrames509

set_option maxHeartbeats 14000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)

/-- Retains original frame/tape/ordinal, but not any ready associated output. -/
def extractOriginalSelectedFrame516 {p : FullProblem} {q : I72.Request}
    (cell : ActualEventCell509 p q) : OriginalSelectedFrame509 p q :=
  let e := cell.1
  let selected := cell.2
  ⟨e.frame,selected.tape,selected.picked,selected.origin,selected.ordinal,selected.node.checked,by
    rw [show selected.origin.pick.head = e.head from selected.head]
    have h : CapturesActualHead e := selected.node.captures
    unfold CapturesActualHead at h
    cases hh : e.head <;> simpa only [hh] using h⟩

theorem every_exact_cell_roundtrips_through_its_output_free_original_frame516
    {p : FullProblem} {q : I72.Request} (cell : ActualEventCell509 p q) :
    realizeCheckedSelectedFrame509 (extractOriginalSelectedFrame516 cell) = some cell := by
  obtain ⟨⟨f,head,outputs⟩,choice⟩ := cell
  have readable := the_actual_frame_outputs_create_its_exact_original_catalogue_cell509
    (extractOriginalSelectedFrame516 ⟨⟨f,head,outputs⟩,choice⟩) outputs
  rw [readable]
  obtain ⟨tape,picked,orig,ord,eq,node,safe⟩ := choice
  change GeneralDeclarativeI65.TapedMatch p.old.state.core q tape f.decl at picked
  change GeneralDeclarativeI65.SelectedHeadOrigin395 (row := f.decl) tape at orig
  change orig.rawOrdinal = f.ordinal at ord
  change orig.pick.head = head at eq
  clear readable
  subst head
  rfl

def erasePrecomputedOutputs516 {p : FullProblem} (ls : List (PhysicalEvent509 p)) :
    List (PhysicalOriginalFrame509 p) :=
  ls.map fun c => ⟨c.1,extractOriginalSelectedFrame516 c.2⟩

theorem the_output_free_frame_catalogue_returns_the_exact_original_cell_at_every_address516
    {p : FullProblem} (ls : List (PhysicalEvent509 p)) :
    readEventFromActualFrameTable509 (erasePrecomputedOutputs516 ls) = readOriginalEventTable509 ls := by
  funext q i
  letI := requestEq509
  cases h : ls[i]? with
  | none =>
    simp [readEventFromActualFrameTable509,readPhysicalSelectedFrame509,erasePrecomputedOutputs516,
      readOriginalEventTable509,List.getElem?_map,h]
  | some c =>
    obtain ⟨source,cell⟩ := c
    by_cases equal : source = q
    · subst source
      simp [readEventFromActualFrameTable509,readPhysicalSelectedFrame509,erasePrecomputedOutputs516,
        readOriginalEventTable509,List.getElem?_map,h,
        every_exact_cell_roundtrips_through_its_output_free_original_frame516]
    · simp [readEventFromActualFrameTable509,readPhysicalSelectedFrame509,erasePrecomputedOutputs516,
        readOriginalEventTable509,List.getElem?_map,h,equal]

theorem a_given_original_tree_is_addressable_by_its_own_frames_without_precomputed_writes516
    {p q d} (t : OriginalSelectedTree508 p q d) :
    OriginalTreeAddressed509
      (readEventFromActualFrameTable509 (erasePrecomputedOutputs516 (originalEventPreorder509 t))) t := by
  rw [the_output_free_frame_catalogue_returns_the_exact_original_cell_at_every_address516]
  exact a_tree_listed_in_the_physical_table_is_addressed509 t _ (fun _ h => h)

theorem each_independent_selected_report_has_some_finite_frame_only_source_and_original_wire516
    {p : FullProblem} (s : SourceLedger502 p) (k : G07Key508) (lo hi : EndpointShape508)
    (uKey : G07UseKey508) (r : Checker408.Result) :
    ExactResidualReport508 p s (.selected k lo hi uKey r) ↔
      ∃ (ls : List (PhysicalOriginalFrame509 p)) (w : G07Wire508),
        checkPostwriteFlat516 s (readEventFromActualFrameTable509 ls)
          (.inr (.selected k lo hi uKey r)) (.inr w) = true := by
  constructor
  · rintro ⟨safe,a,u,d,t,key,useKey,frame,tree,verdict,writes,reads,named,whereInputs⟩
    let ls := erasePrecomputedOutputs516 (originalEventPreorder509 t)
    have addressed :
        OriginalCataloguedProposal509 s (readEventFromActualFrameTable509 ls) k lo hi uKey r
          (originalTreeRows509 t) :=
      ⟨d,t,a,a_given_original_tree_is_addressable_by_its_own_frames_without_precomputed_writes516 t,frame,
        ⟨safe,key,tree,verdict,writes,reads,named,u,useKey,whereInputs⟩,rfl⟩
    obtain ⟨w,ran⟩ := (selected_postwrite_wire_checks_exactly_the_prewrite_addressed_proposals516 ..).mpr
      ⟨originalTreeRows509 t,addressed⟩
    exact ⟨ls,w,ran⟩
  · rintro ⟨ls,w,run⟩
    exact (every_accepted_postwrite_wire_is_original_and_meaningful_at_its_fixed_epoch516
      s (readEventFromActualFrameTable509 ls) _ w run).1

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
