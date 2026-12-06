import NonBorrow660

open C659 C660
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

namespace C660

private theorem bool_false_of_not_true660 (b : Bool) : (¬ b = true) → b = false := by
  cases b <;> simp

/-- A ready dictionary cannot be moved to an independently checked
subject with no ready dictionary, even if the rows and ordinary
verdict agree. The latter equalities are deliberately not premises
for accepting the borrowed report. -/
theorem checked_ready_does_not_replace_unready660
    {f g : List OriginalFile} {q r : OriginalOccurrence} {x y : JointReport}
    (checkedReady : checkJoint f q x = true) (checkedUnready : checkJoint g r y = true)
    (ready : (readyOn x.decision).isSome = true)
    (unready : readyOn y.decision = none) :
    checkJoint g r x = false ∧ checkJoint f q y = false := by
  have diff : x ≠ y := by
    intro e
    have x' : readyOn x.decision = none := e ▸ unready
    rw [x'] at ready
    contradiction
  have a := (checks_joint_iff_its_computed_report660 _ _ _).mp checkedReady
  have b := (checks_joint_iff_its_computed_report660 _ _ _).mp checkedUnready
  constructor
  · apply bool_false_of_not_true660
    intro h
    have c := (checks_joint_iff_its_computed_report660 _ _ _).mp h
    exact diff (Option.some.inj (c.symm.trans b))
  · apply bool_false_of_not_true660
    intro h
    have c := (checks_joint_iff_its_computed_report660 _ _ _).mp h
    exact diff (Option.some.inj (a.symm.trans c))

#print axioms checked_ready_does_not_replace_unready660
end C660
