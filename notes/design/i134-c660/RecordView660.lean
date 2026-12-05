import K2Join659

open Yulang
open C659
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C660
abbrev Val := RegularVal635
abbrev State := RegularInferenceModel.State Unit
abbrev regularLabel := Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.labelKey

/-- Use a guarded block, not a fresh opaque atom for a cycle. This
interpretation is only for the certified single labelled back-edge. -/
def itemState (g : I121.FreshGraph) : State :=
  .block [.record g.field (.inl 0) .emptyRecord] 0

def regularRecord (label : String) (g : I121.FreshGraph) : Val :=
  .record (regularLabel label) (itemState g) .emptyRecord

def hasWrittenBackEdge (g : I121.FreshGraph) : Prop :=
  (⟨g.actualItem,g.actualItem,some g.field⟩ : I121.Edge) ∈ g.edges

instance (g : I121.FreshGraph) : Decidable (hasWrittenBackEdge g) := by
  unfold hasWrittenBackEdge
  infer_instance

theorem item_unfolds_as_same_record (g : I121.FreshGraph) :
    RegularInferenceModel.graph Unit (itemState g) =
      .record g.field (itemState g) .emptyRecord := rfl

def sourceRecordView (g : I121.FreshGraph) (s : Shape) : Option Val :=
  match s with
  | .record label (.cycle id) =>
    if id = g.actualItem ∧ hasWrittenBackEdge g then some (regularRecord label g) else none
  | _ => none

theorem source_record_view_exact660 (g : I121.FreshGraph) (s : Shape) (v : Val) :
    sourceRecordView g s = some v ↔
      ∃ l, s = .record l (.cycle g.actualItem) ∧ hasWrittenBackEdge g ∧ v = regularRecord l g := by
  constructor
  · intro h
    cases s with
    | nominal _ => simp [sourceRecordView] at h
    | list _ => simp [sourceRecordView] at h
    | cycle _ => simp [sourceRecordView] at h
    | record label inner =>
      cases inner with
      | nominal _ => simp [sourceRecordView] at h
      | list _ => simp [sourceRecordView] at h
      | record _ _ => simp [sourceRecordView] at h
      | cycle n =>
        by_cases guard : n = g.actualItem ∧ hasWrittenBackEdge g
        · have eq : regularRecord label g = v := by simpa [sourceRecordView,guard] using h
          exact ⟨label,by rw [guard.1],guard.2,eq.symm⟩
        · simp [sourceRecordView,guard] at h
  · rintro ⟨l,rfl,has,rfl⟩
    simp [sourceRecordView,has]

/-- Restrict the demand to the single written field and one variable.
That variable is instantiated by the actual captured item at [0]. -/
def demandRecordView (g : I121.FreshGraph) (s : Shape) (h : HeadRead) : Option Val :=
  match h.head.first with
  | .record label (.var binder) =>
    match capForWhere h s with
    | [cap] =>
      if cap.name = binder ∧ cap.path = [0] then sourceRecordView g (.record label cap.shape)
      else none
    | _ => none
  | _ => none

theorem matching_capture_recovers_regular_view660 (g : I121.FreshGraph) (h : HeadRead)
    (label binder : String) (w : h.head.first = .record label (.var binder))
    (back : hasWrittenBackEdge g) :
    let s := Shape.record label (.cycle g.actualItem)
    sourceRecordView g s = some (regularRecord label g) ∧
      demandRecordView g s h = some (regularRecord label g) := by
  simp [sourceRecordView,demandRecordView,capForWhere,w,captured,back]

theorem independent_prelude_back_edge660 {files : List OriginalFile}
    {q : OriginalOccurrence} {p : PreludePacket} (auth : PreludeOriginWritten files q p) :
    hasWrittenBackEdge p.graph := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,g⟩ := auth
  obtain ⟨_,_,_,item,_,fld,_,_,_,_,edges⟩ := g.2.2.2
  unfold hasWrittenBackEdge
  rw [item,fld,edges]
  exact List.mem_cons_of_mem _ List.mem_cons_self

#print axioms item_unfolds_as_same_record
#print axioms source_record_view_exact660
#print axioms matching_capture_recovers_regular_view660
#print axioms independent_prelude_back_edge660
end C660
