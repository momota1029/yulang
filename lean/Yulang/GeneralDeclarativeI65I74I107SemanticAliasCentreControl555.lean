import Yulang.GeneralDeclarativeI65I74I107SourceNamedCentrePacket555
import Yulang.GeneralDeclarativeI65I74I107CentrePathDeterminacy555

namespace Yulang.I107FixedGoals550.OriginalCapture35Fixture555

open GeneralDeclarativeI65 (State Fits)
open GeneralDeclarativeI65.I72.NestedInvariant440 (rawNominal)
open CommonNominalFullCarrier (Equivalent)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)
open Yulang.G20OriginalEnd534.ActualRawThree

/-- A local control only. The original C534 state above is not changed. -/
def extraSameMeaningRaw555 : GeneralDeclarativeHead320.State :=
  { raw with equations := rawRows ++ [rawNominal 22 42 36] }

def extraSameMeaningSource555 : State :=
  { s with current := { s.current with ordinary := extraSameMeaningRaw555 } }

theorem the_separate_control_can_fit_two_semantically_equal_but_physically_different_child_ids555 :
    Fits extraSameMeaningSource555 fitModel ∧
    Equivalent (fitModel.assignment 35).1 (fitModel.assignment 36).1 := by
  have fit := current_three_level_sample_has_a_fitting_model_and_no_native_center.1
  refine ⟨⟨⟨⟨fit.1.1.1,?_⟩,fit.1.2⟩,fit.2⟩,eqv_refl _⟩
  intro eq present
  change eq ∈ rawRows ++ [rawNominal 22 42 36] at present
  rcases List.mem_append.mp present with old|new
  · exact fit.1.1.2 eq old
  · have e := List.mem_singleton.mp new
    subst eq
    exact eqv_refl _

theorem semantically_equal_child_ids_do_not_turn_a_distinct_source_path_into_same_identifier555 :
    readPairedSourceCentre555 extraSameMeaningSource555 root decl 0 [0,1,2] [3,4,5] = some (8,35) ∧
    readPairedSourceCentre555 extraSameMeaningSource555 root decl 0 [0,1,2] [3,4,6] = none ∧
    readRawCentrePath555 extraSameMeaningRaw555 asked.upper [21,20,42] [3,4,6] = some 36 ∧
    isDeterministicOnWrittenUnarySteps555 extraSameMeaningRaw555 = false := by
  decide +kernel

end Yulang.I107FixedGoals550.OriginalCapture35Fixture555
