import Yulang.GeneralDeclarativeI65I74SurfaceA2I134RecordView660

open Yulang
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open C660

namespace C662OriginStudy

/-- The bounded regular interpretation erases the original numeric id.
It deliberately does not erase the record label. -/
theorem regular_record_erases_node_number (g h : I121.FreshGraph) (word : String)
    (field : g.field = h.field) : regularRecord word g = regularRecord word h := by
  simp [regularRecord,itemState,field]

/-- Shared semantic record value cannot authorize changing the physical
cycle number in either of the two source views. This is a local
pre-freeze result about the previously bounded one-field case. -/
theorem source_view_equal_value_separate_numbers (g h : I121.FreshGraph) (word : String)
    (field : g.field = h.field) (different : g.actualItem ≠ h.actualItem)
    (hg : hasWrittenBackEdge g) (hh : hasWrittenBackEdge h) :
    let canonical := regularRecord word g
    sourceRecordView g (.record word (.cycle g.actualItem)) = some canonical ∧
    sourceRecordView h (.record word (.cycle h.actualItem)) = some canonical ∧
    sourceRecordView g (.record word (.cycle h.actualItem)) = none ∧
    sourceRecordView h (.record word (.cycle g.actualItem)) = none := by
  have eq := regular_record_erases_node_number g h word field
  exact ⟨by simp [sourceRecordView,hg],by simp [sourceRecordView,hh,eq.symm],
    wrong_cycle_number_rejected660 g word h.actualItem different.symm,
    wrong_cycle_number_rejected660 h word g.actualItem different⟩

/-- Both graph-edge premises here come from independent source preludes,
not from a model selected by the caller. This is a conditional
anti-substitution fact; no claim that a closed source pair was built. -/
theorem authored_preludes_do_not_exchange_occurrence_number
    {files files' : List OriginalFile} {q q' : OriginalOccurrence}
    {p p' : PreludePacket} (word : String)
    (auth : PreludeOriginWritten files q p) (auth' : PreludeOriginWritten files' q' p')
    (field : p.graph.field = p'.graph.field)
    (different : p.graph.actualItem ≠ p'.graph.actualItem) :
    let canonical := regularRecord word p.graph
    sourceRecordView p.graph (.record word (.cycle p.graph.actualItem)) = some canonical ∧
    sourceRecordView p'.graph (.record word (.cycle p'.graph.actualItem)) = some canonical ∧
    sourceRecordView p.graph (.record word (.cycle p'.graph.actualItem)) = none ∧
    sourceRecordView p'.graph (.record word (.cycle p.graph.actualItem)) = none :=
  source_view_equal_value_separate_numbers p.graph p'.graph word field different
    (independent_prelude_back_edge660 auth) (independent_prelude_back_edge660 auth')

private def shifted (g : I121.FreshGraph) : I121.FreshGraph :=
  { g with
    actualItem := g.actualItem + 1
    edges := [⟨g.actualItem + 1,g.actualItem + 1,some g.field⟩] }

/-- Synthetic graph-level contrast, not a proof that shifted is
admissible original-source data or an allocator transition. -/
theorem local_shift_still_requires_exact_number (g : I121.FreshGraph)
    (word : String) (good : hasWrittenBackEdge g) :
    sourceRecordView (shifted g) (.record word (.cycle ((shifted g).actualItem))) =
      sourceRecordView g (.record word (.cycle g.actualItem)) ∧
    sourceRecordView (shifted g) (.record word (.cycle g.actualItem)) = none := by
  have altGood : hasWrittenBackEdge (shifted g) := by simp [hasWrittenBackEdge,shifted]
  have diff : g.actualItem ≠ (shifted g).actualItem := by simp [shifted]
  obtain ⟨exact1,exact2,_,cross⟩ :=
    source_view_equal_value_separate_numbers g (shifted g) word rfl diff good altGood
  exact ⟨exact2.trans exact1.symm,cross⟩

/-- The same restriction applies when the number is carried by a
genuine singleton field capture on the demand side. The capture does
not make the other graph's number valid. -/
theorem demand_capture_preserves_actual_number (g : I121.FreshGraph) (h : HeadRead)
    (label binder : String) (head : h.head.first = .record label (.var binder))
    (edge : hasWrittenBackEdge g) (other : Nat) (diff : other ≠ g.actualItem) :
    demandRecordView g (.record label (.cycle g.actualItem)) h = some (regularRecord label g) ∧
      demandRecordView g (.record label (.cycle other)) h = none := by
  refine ⟨(matching_capture_recovers_regular_view660 g h label binder head edge).2,?_⟩
  simp [demandRecordView,capForWhere,head,captured,sourceRecordView,diff]

#print axioms regular_record_erases_node_number
#print axioms source_view_equal_value_separate_numbers
#print axioms authored_preludes_do_not_exchange_occurrence_number
#print axioms local_shift_still_requires_exact_number
#print axioms demand_capture_preserves_actual_number

end C662OriginStudy
