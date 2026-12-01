import Yulang.GeneralDeclarativeI65I74G08FinitePlain521
import Yulang.GeneralDeclarativeI65I74G08FixedMeanings521
import Yulang.GeneralDeclarativeI65I74G08ActualOuterRivalFixture520

set_option maxHeartbeats 42000000
set_option maxRecDepth 47000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

open RetainedFull445 (FullProblem liftProblem)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessOrigins350 (Table Attached attach support visible_iff)
open SourceSupport502 (SourceLedger502)

def normalizedPlainRows521 : List Equation := wholeFixtureRows517.take 3
def normalizedPlainCore521 : GeneralDeclarativeI65.State :=
  {outerMixedCore520 with current := {outerMixedCore520.current with
    ordinary := ⟨⟨[],[]⟩,normalizedPlainRows521⟩}}
def normalizedPlainProblem521 : FullProblem :=
  liftProblem ⟨⟨normalizedPlainCore521,⟨fun _ _ _ _ => none⟩⟩,literalPlainRequest518⟩

def normalizedCenterOrdinaryRow521 : Equation := PlainMerged416.variantRow416 11 fixtureTag517 31

/-- Centre is literally known as a source coordinate but its equation
is owned by an unfinished demand. Only backed endpoint rows tell the
head's tag; the example has no syntactic join row to inspect. -/
def normalizedPlainTable521 (lowerReady : Bool) : Table :=
  ⟨if lowerReady then [PlainMerged416.variantRow416 10 fixtureTag517 30,
      PlainMerged416.variantRow416 12 fixtureTag517 32]
    else [PlainMerged416.variantRow416 12 fixtureTag517 32],
    [(normalizedCenterOrdinaryRow521,711)],[]⟩

def normalizedPlainAttached521 (lowerReady : Bool) :
    Attached normalizedPlainCore521.current.ordinary (normalizedPlainTable521 lowerReady) :=
  (attach _ _).get (by cases lowerReady <;> decide +kernel)

def normalizedPlainLedger521 (lowerReady : Bool) : SourceLedger502 normalizedPlainProblem521 where
  done := (· ∈ (normalizedPlainTable521 lowerReady).released)
  backed := support (normalizedPlainAttached521 lowerReady)
  table := normalizedPlainTable521 lowerReady
  frames := []
  tableAttached := ⟨normalizedPlainAttached521 lowerReady⟩
  released := by intro _ _; rfl
  visible := fun e => (visible_iff (normalizedPlainAttached521 lowerReady) e).symm

def normalizedFixedPlainReport521 : G08PlainReport521 :=
  ⟨0,{actualLocalWholeReport517 with declaration := 1}⟩

theorem three_binders_capture_the_same_nonlinear_payload_without_requiring_a_literal_join_row_or_center_release521 :
    checkFinitePlain521 normalizedPlainProblem521 (normalizedPlainLedger521 true)
      normalizedFixedPlainReport521 [30,31,32,0] = true ∧
    normalizedCenterOrdinaryRow521 ∉ GeneralDeclarativeWitnessOrigins350.visible (normalizedPlainTable521 true) ∧
    checkLocalPlainWholeReport517 normalizedPlainProblem521.old.state normalizedPlainProblem521.old.root
      normalizedFixedPlainReport521.localReport localWholePhysicalWitness517 = false := by
  decide +kernel

theorem unknown_lower_cannot_borrow_center_or_swap_binders_positions_and_issuer521 :
    checkFinitePlain521 normalizedPlainProblem521 (normalizedPlainLedger521 false)
      normalizedFixedPlainReport521 [30,31,32,0] = false ∧
    checkFinitePlain521 normalizedPlainProblem521 (normalizedPlainLedger521 true)
      normalizedFixedPlainReport521 [30,32,31,0] = false ∧
    checkFinitePlain521 normalizedPlainProblem521 (normalizedPlainLedger521 true)
      normalizedFixedPlainReport521 [30,31,32,1] = false ∧
    checkFinitePlain521 normalizedPlainProblem521 (normalizedPlainLedger521 true)
      {normalizedFixedPlainReport521 with visible := 1} [30,31,32,0] = false ∧
    checkFinitePlain521 normalizedPlainProblem521 (normalizedPlainLedger521 true)
      normalizedFixedPlainReport521 [30,31,32,0,0] = false := by
  decide +kernel

theorem the_normalized_ordinary_source_has_an_actual_old_fit_with_the_same_noninteger_union521 :
    Fits normalizedPlainProblem521.old.state mergeFixtureModel517 ∧
    (mergeFixtureModel517.assignment 31).1 = .union (.base .str) (CommonNominalFullCarrier.variant 99 (.base .str)) := by
  have fit := real_three_binder_merge_has_an_old_fit_with_a_noninteger_union517
  have old := fit.1
  refine ⟨⟨⟨⟨old.1.1.1,?_⟩,old.1.2⟩,old.2⟩,fit.2⟩
  intro e seen
  exact old.1.1.2 e (List.mem_of_mem_take seen)

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
