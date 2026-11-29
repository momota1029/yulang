import Yulang.GeneralDeclarativeI65I74G09FrameBatchRound523

set_option maxHeartbeats 55000000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open ResidualScope508

/-- A local event realization keeps one slot at every original index.
A failed B6 read is none at its own slot, not an empty event. -/
def sparseG09FrameEvents523 {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p)) :
    List (Option (PhysicalEvent509 p)) :=
  frames.map fun x => (realizeCheckedSelectedFrame509 x.2).map (fun e => ⟨x.1,e⟩)

def readSparseG09Event523 {p : FullProblem} (events : List (Option (PhysicalEvent509 p))) :
    ReadActualEvents509 p := fun q i =>
  letI := requestEq509
  match events[i]? with
  | some (some ⟨actual,cell⟩) => if same : actual = q then some (same ▸ cell) else none
  | _ => none

theorem the_sparse_realization_reads_exactly_the_original_frame_slot_without_relocation523
    {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p)) :
    readSparseG09Event523 (sparseG09FrameEvents523 frames) = readEventFromActualFrameTable509 frames := by
  funext q i
  letI := requestEq509
  cases present : frames[i]? with
  | none => simp [sparseG09FrameEvents523,readSparseG09Event523,readEventFromActualFrameTable509,
      readPhysicalSelectedFrame509,List.getElem?_map,present]
  | some x =>
    obtain ⟨source,f⟩ := x
    by_cases same : source = q
    · subst source
      cases hit : realizeCheckedSelectedFrame509 f <;>
        simp [sparseG09FrameEvents523,readSparseG09Event523,readEventFromActualFrameTable509,
          readPhysicalSelectedFrame509,List.getElem?_map,present,hit]
    · cases hit : realizeCheckedSelectedFrame509 f <;>
        simp [sparseG09FrameEvents523,readSparseG09Event523,readEventFromActualFrameTable509,
          readPhysicalSelectedFrame509,List.getElem?_map,present,hit,same]

theorem a_missing_b6_before_a_reachable_frame_does_not_change_that_frames_original_index523
    {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p))
    (q : I72.Request) (index : Nat) (e : ActualEventCell509 p q) :
    readSparseG09Event523 (sparseG09FrameEvents523 frames) q index = some e ↔
      ∃ f : OriginalSelectedFrame509 p q, frames[index]? = some ⟨q,f⟩ ∧
        realizeCheckedSelectedFrame509 f = some e := by
  rw [the_sparse_realization_reads_exactly_the_original_frame_slot_without_relocation523]
  exact actual_frame_table_never_accepts_an_unplaced_event509 frames q index e

def actualFrameIndex523 {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p))
    (q : I72.Request) : Option Nat :=
  frames.findIdx? (fun x => eqOriginalWhereDemand523 x.1 q)

def checkDistinctG09OriginalFrames523 {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p)) : Bool :=
  letI := requestEq509
  decide ((frames.map Sigma.fst).Nodup)

theorem a_distinct_original_frame_index_lookup_recovers_a_successful_slot_without_skipping_holes523
    {p : FullProblem} (frames : List (PhysicalOriginalFrame509 p))
    (checked : checkDistinctG09OriginalFrames523 frames = true)
    (q : I72.Request) {i : Nat} {e : ActualEventCell509 p q}
    (seen : readEventFromActualFrameTable509 frames q i = some e) :
    actualFrameIndex523 frames q = some i := by
  letI := requestEq509
  have nodup : (frames.map Sigma.fst).Nodup := of_decide_eq_true checked
  obtain ⟨f,atFrame,_⟩ := (actual_frame_table_never_accepts_an_unplaced_event509 ..).mp seen
  let test := fun x : PhysicalOriginalFrame509 p => eqOriginalWhereDemand523 x.1 q
  let index := frames.findIdx test
  have lookup : actualFrameIndex523 frames q = some index :=
    List.findIdx?_eq_some_of_exists
      (show ∃ x ∈ frames, test x from
        ⟨⟨q,f⟩,List.mem_of_getElem? atFrame,(original_where_demand_compare_iff_same_occurrence_and_all_fields523 ..).mpr rfl⟩)
  have raw : frames.findIdx? test = some index := lookup
  obtain ⟨within,h,_⟩ := List.findIdx?_eq_some_iff_getElem.mp raw
  have same : (frames[index]'within).1 = q := (original_where_demand_compare_iff_same_occurrence_and_all_fields523 ..).mp h
  have first : (frames.map Sigma.fst)[i]? = some q := by simp [List.getElem?_map,atFrame]
  have last : (frames.map Sigma.fst)[index]? = some q := by
    rw [List.getElem?_map,List.getElem?_eq_getElem within]
    exact congrArg some same
  have eq := nodup.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp first).choose (first.trans last.symm)
  exact eq.symm ▸ lookup

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
