import VisibilityLedger660

open C659 C660
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

namespace C660

theorem checks_joint_iff_its_computed_report660 (f : List OriginalFile)
    (q : OriginalOccurrence) (j : JointReport) :
    checkJoint f q j = true ↔ runJoint f q = some j :=
  (checked_joint_exact659 f q j).trans (joint_report_exact659 f q j).symm

/-- Even if authenticated original subjects have the same physical row
graph, an ordinary election report cannot be used across differing
original decisions. A physical graph is not an authorization for a
ready dictionary, nor evidence that K2 did not occur. -/
theorem different_ordinary_results_cannot_be_borrowed660
    {f g : List OriginalFile} {q r : OriginalOccurrence} {x y : JointReport}
    {p s : ScopedTypedWhere654}
    (validX : checkJoint f q x = true) (validY : checkJoint g r y = true)
    (typedX : ordinaryTyped x.decision = some p) (typedY : ordinaryTyped y.decision = some s)
    (different : p.decision ≠ s.decision) :
    checkJoint f q y = false ∧ checkJoint g r x = false := by
  have notEqual : x ≠ y := by
    intro equal
    have t := congrArg (fun j : JointReport => ordinaryTyped j.decision) equal
    rw [typedX,typedY] at t
    exact different (congrArg ScopedTypedWhere654.decision (Option.some.inj t))
  have seenX := (checks_joint_iff_its_computed_report660 _ _ _).mp validX
  have seenY := (checks_joint_iff_its_computed_report660 _ _ _).mp validY
  constructor
  · cases h : checkJoint f q y with
    | false => rfl
    | true =>
      have altered := (checks_joint_iff_its_computed_report660 _ _ _).mp h
      exact False.elim (notEqual (Option.some.inj (seenX.symm.trans altered)))
  · cases h : checkJoint g r x with
    | false => rfl
    | true =>
      have altered := (checks_joint_iff_its_computed_report660 _ _ _).mp h
      exact False.elim (notEqual (Option.some.inj (altered.symm.trans seenY)))

#print axioms checks_joint_iff_its_computed_report660
#print axioms different_ordinary_results_cannot_be_borrowed660
end C660
