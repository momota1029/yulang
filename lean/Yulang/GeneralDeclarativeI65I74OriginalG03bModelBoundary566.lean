import Yulang.GeneralDeclarativeI65I74OriginalG03bWireCheck566

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalG03b565

open RetainedFull445 (FullProblem)
open WhereSites450 (ParentSelection)
open SourceSupport502 (OriginalFiniteSourceStage561)
open GeneralDeclarativeHead320 (Equation Models)
open GeneralDeclarativeCaptureClosure320 (ordinary_models)
open GeneralDeclarativeMergeCenters324 (centerPair)
open GeneralNominalCommonBridge (Assignment)
open CommonNominalFullCarrier (Equivalent)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_trans)

/-- Same authored rhs gives model equivalence, not a proof of raw Alias.
Read the same two actual before rows named by the independent events. -/
theorem applied_original_centres_are_equivalent566 {p : FullProblem}
    {stage : OriginalFiniteSourceStage561 p} {parent : ParentSelection p.old}
    {before after : RawState565}
    (step : AppliedOriginalCentrePair565 p stage parent before after)
    (m : Assignment) (valid : Models before m) :
    Equivalent (m step.leftPoint.center).1 (m step.rightPoint.center).1 := by
  have equations := congrArg GeneralDeclarativeHead320.State.equations step.beforeExact
  have left : (⟨step.leftPoint.center,step.rhs⟩ : Equation) ∈ before.equations := by
    rw [equations,← step.leftIs]
    exact List.mem_of_getElem? step.leftAuthor.placed
  have right : (⟨step.rightPoint.center,step.rhs⟩ : Equation) ∈ before.equations := by
    rw [equations,← step.rightIs]
    exact List.mem_of_getElem? step.rightAuthor.placed
  have a := valid.2 _ left
  have b := valid.2 _ right
  exact eqv_trans a ⟨b.2,b.1⟩

/-- The applied pair conserves every raw model although the positive
return wire at a fixed original point need not be phase invariant. -/
theorem actual_original_phase_models_iff566 {p : FullProblem}
    {stage : OriginalFiniteSourceStage561 p} {parent : ParentSelection p.old}
    {before after : RawState565}
    (step : AppliedOriginalCentrePair565 p stage parent before after) (m : Assignment) :
    Models after m ↔ Models before m := by
  rw [step.applied,ordinary_models]
  refine ⟨And.left,?_⟩
  intro valid
  refine ⟨valid,?_⟩
  have same := applied_original_centres_are_equivalent566 step m valid
  intro atom present
  simp only [centerPair,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl|rfl
  · exact same.2
  · exact same.1

end Yulang.GeneralDeclarativeI65.I72.OriginalG03b565
