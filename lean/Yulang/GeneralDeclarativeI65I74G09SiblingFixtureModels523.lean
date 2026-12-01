import Yulang.GeneralDeclarativeI65I74G09SiblingEndToEnd523
import Yulang.GeneralDeclarativeI65I74G07FrozenCounterexample509

set_option maxHeartbeats 48000000
set_option maxRecDepth 45000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
open RetainedFull445 (FullProblem)
open ResidualScope508
open CommonNominalFullCarrier (Ty variant)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)

def g09ActualSiblingBatch523 : List (RetainedEquation g09SiblingState523) :=
  g09ActualSiblingRows523.get (by decide +kernel)

def g09AfterRealSibling523 : FullProblem :=
  applyNovelG09Rows523 g09SiblingProblem523 g09ActualSiblingBatch523

private def g09OuterValue523 : Ty := variant 40 (variant 20 (.base .int))

/-- The focal associated target is str, while the other occurrence's
output target is varied independently in the original model. -/
def g09SiblingModel523 (chosen : Inference.Base) : I72.Model :=
  ⟨fun n => if n = 2 then (g09OuterValue523,Common.rowEmpty)
    else if n = 80 then (.base .str,Common.rowEmpty) else if n = 89 then (.base chosen,Common.rowEmpty)
    else g09ActualIntModel522.assignment n,
    g09ActualIntModel522.authoredValues,g09ActualIntModel522.nativeSyntax⟩

private theorem g09SiblingModel_old_fits523 (chosen : Inference.Base) :
    Fits g09SiblingState523 (g09SiblingModel523 chosen) := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro _ no; cases no
  · intro _ no; cases no
  · intro row seen
    change row ∈ [g09TagRow522,OpenTail414.intRow 1,g09SiblingOuterRow523] at seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl|rfl|rfl <;> exact eqv_refl _
  · intro _ no; cases no
  · intro row seen
    change row ∈ [_,_] at seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl|rfl <;> rfl

private def g09RealSiblingRetainedRow523 : RetainedEquation g09SiblingState523 :=
  ⟨g09SiblingWriter523,g09SiblingWriterFrame523,⟨0,by decide⟩,
    g09SiblingWriterEvent523.outputs ⟨0,by decide⟩⟩

private theorem g09AfterRealSibling_single_row523 :
    g09AfterRealSibling523.state.retained = [g09RealSiblingRetainedRow523] := by
  rfl

theorem the_actual_g09_sibling_write_is_nonvacuous_and_cannot_set_the_focal_expected_output523 :
    FitsFull g09SiblingProblem523.state (g09SiblingModel523 .str) ∧
    ¬ FitsFull g09AfterRealSibling523.state (g09SiblingModel523 .str) ∧
    FitsFull g09AfterRealSibling523.state (g09SiblingModel523 .int) ∧
    (g09SiblingModel523 .int).assignment 80 = (.base .str,Common.rowEmpty) := by
  refine ⟨⟨g09SiblingModel_old_fits523 .str,?_⟩,?_,⟨g09SiblingModel_old_fits523 .int,?_⟩,rfl⟩
  · intro _ no; cases no
  · intro fit
    have atRow := fit.2 g09RealSiblingRetainedRow523 (g09AfterRealSibling_single_row523 ▸ List.mem_cons_self)
    obtain ⟨v,same,meaning⟩ := atRow
    change some (89, .base .int) = some (89,v) at same
    have h := (Prod.mk.inj (Option.some.inj same)).2
    subst v
    exact ResidualScope508.Counterexample509.str_is_not_equivalent_to_the_real_int_rhs509 meaning
  · intro row inRows
    change row ∈ g09AfterRealSibling523.state.retained at inRows
    rw [g09AfterRealSibling_single_row523] at inRows
    obtain rfl := List.mem_singleton.mp inRows
    exact ⟨.base .int,rfl,eqv_refl _⟩

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522.Fixture
