import Yulang.GeneralDeclarativeI65I74SurfaceA2S5PayloadGoal605

/-! Discharge the independent structural continuation, without turning
it into a K2 verdict or threading the candidate's named output into it. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Payload
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open SurfaceA1Goal570 (itemType returned labelKey)

/-- The closed field step has the actual original binder and port
identities; the other first-read cases have no such continuation. -/
theorem unchanged_scoped_s5c_original_payload_continuation_holds :
    ScopedS5cOriginalPayloadContinuation605 := by
  intro b f q c auth call
  obtain ⟨p,seats,t,roster,exactRoster,run,first⟩ :=
    unchanged_scoped_s5b_original_first_inspection_holds b f q c auth call
  have next : ∃ cont, followOriginal b q = some cont ∧ ExactContinuation f q c t cont := by
    cases t with
    | noUniqueRoot | noWrittenWhere | noChildHead =>
      exact ⟨none,by simp [followOriginal,run],rfl⟩
    | inspected d outer attempts =>
      cases outer with
      | named i k port => exact ⟨none,by simp [followOriginal,run],rfl⟩
      | recordRoot i l entry port =>
        obtain ⟨_,w,dem,obs,_,_,_⟩ := first
        obtain ⟨r,arg,origin,operand,label,field,distinct⟩ :=
          exact_recursive_outer_determines_its_written_payload_coordinates exactRoster.prepared obs
        obtain ⟨_,_,callId,_,itemId,_,_⟩ := dem
        obtain ⟨_,_,_,_,_,_,_,entryAt,_,portAt,_⟩ := obs
        refine ⟨some ⟨i,l,entry,port,0,returned i⟩,?_,callId,itemId,r,arg,origin,operand,label,entryAt,portAt,rfl,distinct⟩
        simp [followOriginal,run,roster,field]
  obtain ⟨cont,follow,exactStep⟩ := next
  exact ⟨p,seats,t,cont,roster,exactRoster,run,first,follow,exactStep⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Payload
