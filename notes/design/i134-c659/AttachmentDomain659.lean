import JointIntroduction659

open C659
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C659

/-- The raw checker can authenticate rows without electing a role.
Only an observed ordinary election authorizes attaching that graph to
the prior final result. If attached, it is exactly the raw graph. -/
theorem joint_attachment_domain_exact659 (files : List OriginalFile)
    (q : OriginalOccurrence) (v : FinalView655) (g : SharedGraph) :
    runJoint files q = some ⟨v,some g⟩ ↔
      runFinalView655 files q = some v ∧ (ordinaryInput v).isSome = true ∧
      runGraph files q = some g := by
  constructor
  · intro joint
    obtain ⟨old,extra⟩ := (joint_report_exact659 _ _ _).mp joint
    refine ⟨(final_view_exact655 _ _ _).mpr old,?_⟩
    cases h : ordinaryInput v with
    | none => simp [RowExtensionWritten,h] at extra
    | some p =>
      change RowExtensionWritten files q v (some g) at extra
      rw [RowExtensionWritten,h] at extra
      obtain ⟨g',eq,w⟩ := extra
      cases Option.some.inj eq
      exact ⟨rfl,(make_graph_exact659 _ _ _).mpr w⟩
  · rintro ⟨old,ordinary,raw⟩
    have w := (final_view_exact655 _ _ _).mp old
    apply (joint_report_exact659 _ _ _).mpr
    refine ⟨w,?_⟩
    cases h : ordinaryInput v with
    | none => simp [h] at ordinary
    | some p =>
      change RowExtensionWritten files q v (some g)
      simp only [RowExtensionWritten,h]
      exact ⟨g,rfl,(make_graph_exact659 _ _ _).mp raw⟩

theorem joint_no_attachment_domain_exact659 (files : List OriginalFile)
    (q : OriginalOccurrence) (v : FinalView655) :
    runJoint files q = some ⟨v,none⟩ ↔
      runFinalView655 files q = some v ∧ ordinaryInput v = none := by
  rw [joint_report_exact659]
  constructor
  · rintro ⟨old,extra⟩
    refine ⟨(final_view_exact655 _ _ _).mpr old,?_⟩
    cases h : ordinaryInput v with
    | none => rfl
    | some p =>
      change RowExtensionWritten files q v none at extra
      simp [RowExtensionWritten,h] at extra
  · rintro ⟨old,nonordinary⟩
    refine ⟨(final_view_exact655 _ _ _).mp old,?_⟩
    simp [RowExtensionWritten,nonordinary]

#print axioms joint_attachment_domain_exact659
#print axioms joint_no_attachment_domain_exact659
end C659
