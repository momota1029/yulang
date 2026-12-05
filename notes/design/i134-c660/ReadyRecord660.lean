import RecordView660
import ActualReceipt659
import ActualSolvability659

open C659 C659Actual C657Receipt
open Yulang
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

namespace C660

def resolvedReceiver (p : ScopedTypedWhere654) : Shape :=
  shapeAtRead p.prelude.graph p.inputs.source.argument.call.receiver

def locatedSource (p : ScopedTypedWhere654) (d : ReadyWhereDict654)
    (s : FileSite) (v : Shape) : Option Val :=
  if s = d.valuePair.receiver then sourceRecordView p.prelude.graph v else none

def locatedDemand (p : ScopedTypedWhere654) (d : ReadyWhereDict654)
    (s : FileSite) (v : Pat) : Option Val :=
  if s = d.valuePair.pattern ∧ v = d.selected.head.head.first
  then demandRecordView p.prelude.graph (resolvedReceiver p) d.selected.head
  else none

/-- Under an actually authored matching record pattern, the two original
first-value windows admit one concrete *recursive* value. The row position
remains separate and the existing election is not used to invent a value. -/
theorem verified_record_anchors660 {files : List OriginalFile} {q : OriginalOccurrence}
    {j : JointReport} {p : ScopedTypedWhere654} {d : ReadyWhereDict654}
    (checked : checkJoint files q j = true) (ready : readyOn j.decision = some (p,d))
    {label callee arg binder : String}
    (argAt : p.inputs.source.argument.call.receiver = .record label callee arg)
    (headAt : d.selected.head.head.first = .record label (.var binder)) :
    OriginalValuePairWritten files p d ∧
    locatedSource p d d.valuePair.receiver (resolvedReceiver p) = some (regularRecord label p.prelude.graph) ∧
    locatedDemand p d d.valuePair.pattern d.selected.head.head.first =
      some (regularRecord label p.prelude.graph) ∧
    RegularInferenceModel.graph Unit (itemState p.prelude.graph) =
      .record p.prelude.graph.field (itemState p.prelude.graph) .emptyRecord := by
  obtain ⟨_,_,_,_,_,_,_,_,pair,ob⟩ := verified_ready_wire_and_physical_receipt659 checked ready
  have w : TypedElectionWritten files q p := ob.1.1
  have back := independent_prelude_back_edge660 w.2.2.2.1
  have argShape : resolvedReceiver p = .record label (.cycle p.prelude.graph.actualItem) := by
    simp [resolvedReceiver,argAt,shapeAtRead]
  obtain ⟨a,b⟩ := matching_capture_recovers_regular_view660 p.prelude.graph d.selected.head label binder headAt back
  refine ⟨pair,?_,?_,item_unfolds_as_same_record _⟩
  · simpa [locatedSource,argShape] using a
  · simpa [locatedDemand,argShape] using b

theorem wrong_file_window_is_not_an_anchor660 (p : ScopedTypedWhere654) (d : ReadyWhereDict654)
    (actualSite demandSite : FileSite) (shape : Shape) (pat : Pat)
    (actual : actualSite ≠ d.valuePair.receiver) (demand : demandSite ≠ d.valuePair.pattern) :
    locatedSource p d actualSite shape = none ∧ locatedDemand p d demandSite pat = none := by
  simp [locatedSource,locatedDemand,actual,demand]

/-- Apply the concrete interpretation to the original kept 567-byte
example (with the unmodified child), not to an assumed successful source. -/
theorem ready_actual_record_anchors660 :
    ∃ p t, checkJoint active call (actualBundle p t) = true ∧
      OriginalValuePairWritten active p ordinaryDictionary659 ∧
      locatedSource p ordinaryDictionary659 ordinaryDictionary659.valuePair.receiver (resolvedReceiver p) =
        some (regularRecord "n" p.prelude.graph) ∧
      locatedDemand p ordinaryDictionary659 ordinaryDictionary659.valuePair.pattern
        ordinaryDictionary659.selected.head.head.first = some (regularRecord "n" p.prelude.graph) := by
  obtain ⟨p,t,typed,_,check,ready⟩ := actual_joint_ready659
  have orig := typed.2.2.1.1
  have same : p.inputs.source = activeInput := Option.some.inj
    (((source_ingress_exact _ _ _).mpr orig).symm.trans active_guarded)
  have arg : p.inputs.source.argument.call.receiver = .record "n" "j" "a" := by rw [same]; rfl
  have pat : ordinaryDictionary659.selected.head.head.first = .record "n" (.var "a") := rfl
  obtain ⟨pair,src,dmd,_⟩ := verified_record_anchors660 check ready arg pat
  exact ⟨p,t,check,pair,src,dmd⟩

#print axioms verified_record_anchors660
#print axioms wrong_file_window_is_not_an_anchor660
#print axioms ready_actual_record_anchors660
end C660
