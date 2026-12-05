import RecordView660

open C660
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C660

/-- An independent sentence about the original matching layout:
no produced capture packet or solver model occurs as a premise. -/
def WrittenRegularCapture (g : I121.FreshGraph) (s : Shape) (h : HeadRead) (v : Val) : Prop :=
  ∃ label binder, h.head.first = .record label (.var binder) ∧
    s = .record label (.cycle g.actualItem) ∧ hasWrittenBackEdge g ∧ v = regularRecord label g

theorem demand_record_view_exact660 (g : I121.FreshGraph) (s : Shape) (h : HeadRead) (v : Val) :
    demandRecordView g s h = some v ↔ WrittenRegularCapture g s h v := by
  constructor
  · intro got
    cases shape : h.head.first with
    | var _ => simp [demandRecordView,shape] at got
    | nominal _ => simp [demandRecordView,shape] at got
    | list _ => simp [demandRecordView,shape] at got
    | record label inside =>
      cases inside with
      | nominal _ => simp [demandRecordView,shape] at got
      | list _ => simp [demandRecordView,shape] at got
      | record _ _ => simp [demandRecordView,shape] at got
      | var binder =>
        cases s with
        | nominal _ => simp [demandRecordView,capForWhere,shape,captured] at got
        | list _ => simp [demandRecordView,capForWhere,shape,captured] at got
        | cycle _ => simp [demandRecordView,capForWhere,shape,captured] at got
        | record actual datum =>
          by_cases same : label = actual
          · subst actual
            have interpreted : sourceRecordView g (.record label datum) = some v := by
              simpa [demandRecordView,capForWhere,shape,captured] using got
            obtain ⟨l,atValue,back,value⟩ := (source_record_view_exact660 _ _ _).mp interpreted
            have fields := Shape.record.inj atValue
            exact ⟨label,binder,shape,congrArg (Shape.record label) fields.2,back,
              value.trans (congrArg (fun f => regularRecord f g) fields.1.symm)⟩
          · simp [demandRecordView,capForWhere,shape,captured,same] at got
  · rintro ⟨label,binder,pat,rfl,back,rfl⟩
    exact (matching_capture_recovers_regular_view660 g h label binder pat back).2

theorem the_two_generated_views_agree660 {g : I121.FreshGraph} {s : Shape} {h : HeadRead} {v : Val}
    (got : demandRecordView g s h = some v) :
    sourceRecordView g s = some v := by
  obtain ⟨label,binder,pat,rfl,back,rfl⟩ :=
    (demand_record_view_exact660 _ _ _ _).mp got
  exact (matching_capture_recovers_regular_view660 g h label binder pat back).1

#print axioms demand_record_view_exact660
#print axioms the_two_generated_views_agree660
end C660
