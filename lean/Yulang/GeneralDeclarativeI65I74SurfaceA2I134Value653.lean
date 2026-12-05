import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Scope653
import Yulang.GeneralDeclarativeI65I74SurfaceA2I136Proof651

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

open I125Upper643 I133 I133.I136

/-- The known role result on the *actual computed projected program*,
with the old C640 model guarantees on its very wire. This result does
not identify a synthetic nominal shape with an original value. -/
def ProjectedRoleCertificate (files : List OriginalFile) (q : OriginalOccurrence)
    (report : Report635) (wire : Wire635) (trace : ScopedRoleTrace) : Prop :=
  ∃ project packed f p x l r,
    scopedShape files q = some project ∧ SourceIngress files q project.input ∧
    lexicalPack project.files project.occurrence = some packed ∧
    SourceWritten645 packed.emit.toUTF8 packed.blocks.length (.second f p x l r) ∧
    RoleWireModelWritten643 f l r wire ∧
    ∃ left right, RoleTraceWritten project.files packed report wire left right trace

theorem scoped_projected_role_certificate (files : List OriginalFile) (q : OriginalOccurrence)
    (report : Report635) (wire : Wire635) (trace : ScopedRoleTrace)
    (run : scopedShapeOutcome files q = some (.resolved (.role report wire trace))) :
    ProjectedRoleCertificate files q report wire trace := by
  unfold scopedShapeOutcome at run
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at run
  obtain ⟨project,read,ran⟩ := run
  have written := reverse651 project.files project.occurrence
    (.resolved (.role report wire trace)) (decide_eq_true ran)
  change ResultWritten650 project.files project.occurrence (.resolved (.role report wire trace)) at written
  obtain ⟨packed,_,src,r,w,static,_,_,source,answer,traced⟩ := written
  cases r <;> cases w <;> simp only [TracedAnswerWritten] at traced
  all_goals try contradiction
  obtain ⟨rfl,rfl,traceWritten⟩ := traced
  cases src with
  | first => exact False.elim answer
  | second f p x l r =>
    have models : RoleWireModelWritten643 f l r wire := answer.choose_spec.choose_spec.2.2.2.2.2.2
    exact ⟨project,packed,f,p,x,l,r,read,(scoped_shape_source _ _ _ read).1,
      (lexical_pack_exact _ _ _).mpr static.1,source,models,_,_,traceWritten⟩

/-- Conditioned only on the old recovered positional assignment map,
every projected value solution and every independently written row
solution are preserved together by the separate solver components.
The result quantifies all assignments to both sorts. -/
theorem actual_projected_wire_and_original_row_product
    (files : List OriginalFile) (q : OriginalOccurrence)
    (report : Report635) (wire : Wire635) (trace : ScopedRoleTrace)
    (run : scopedShapeOutcome files q = some (.resolved (.role report wire trace))) :
    ∃ project f l r,
      scopedShape files q = some project ∧ SourceIngress files q project.input ∧
      (∀ j pair, recoverPhysical635 f wire j = some pair ↔ AuthPhysical635 f l r j pair) ∧
      (∀ j pair (_recover : recoverPhysical635 f wire j = some pair) v s rows,
        PhysicalAssignment635 pair v s →
        ((PhysicalMeaning635 pair v ∧ SourceRosterRows project.input rows) ↔
          ((solveWrittenInputs (physicalEdges635 pair)).Models (fun _ _ => True) s ∧
            rows (.seed project.input.argument.callbackSite) = project.input.argument.body.seed ∧
            GlobalModel (rosterFlows project.input) rows))) := by
  obtain ⟨proj,_,f,_,_,l,r,read,written,_,_,models,_⟩ :=
    scoped_projected_role_certificate _ _ _ _ _ run
  refine ⟨proj,f,l,r,read,written,(fun j => (models j).1),?_⟩
  intro j pair recover v s rows assigned
  have real := (models j).2 pair ((models j).1 pair |>.mp recover)
  rw [real.2.2.2.1 v s assigned,roster_model_exact]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
