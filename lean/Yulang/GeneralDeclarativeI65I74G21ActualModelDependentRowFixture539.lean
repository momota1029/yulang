import Yulang.GeneralDeclarativeI65I74G21ParametricCarrierExact539

set_option maxHeartbeats 22000000
set_option maxRecDepth 28000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537

open GeneralDeclarativeI65 (State Model Fits)
open CommonRecursiveNominalIntervals (Endpoint)
open GeneralDeclarativeHead320 (Equation)
open CommonDeclaredNominalInspection (Kind)
open CommonNominalFullCarrier (Equivalent)

def secondLowerWithDifferentRow539 : Endpoint Nat :=
  .nominal 9 [Fixture.row 13,Fixture.val 5,Fixture.row 12,scalarArgument .int]

def secondNominalWithDifferentRow539 : Equation :=
  ⟨5,.nominal 9 [.variable 13,.variable 5,.variable 12,literalScalar536 .int]⟩

def sourceWithDifferentRowVertices539 : State :=
  replaceOrdinary536 {recursiveState537 with origins := [{lo with endpoint := sameNumberLeft537},hi,
    ⟨5,secondDemand537.occurrence,secondLowerWithDifferentRow539⟩,
    ⟨6,secondDemand537.occurrence,right⟩]}
    ⟨⟨[.rowLe (.var 5) (.var 13)],[]⟩,
      [sameNumberRaw537,secondNominalWithDifferentRow539,rawLeaf]⟩

def secondOriginalRow539 : OriginalRowSite539 2 := ⟨secondSite537,0,13⟩

def differentRowTopology539 : RowAwareTable539 6 := fun i =>
  (#v[⟨some (.value 1),.nominal 9 [(.row,2),(.value,1),(.row,4),(.value,5)]⟩,
    ⟨some (.value 5),.nominal 9 [(.row,3),(.value,1),(.row,4),(.value,5)]⟩,
    ⟨some (.effectRow 5),.namedRow 5⟩,
    ⟨some (.effectRow 13),.namedRow 13⟩,
    ⟨some (.effectRow 12),.namedRow 12⟩,
    ⟨none,.base .int⟩] : Vector (RowAwareCell539 6) 6).get i

def differentRowWires539 : Fin 6 → RowAwareNodeWire539 2 6 := fun i =>
  (#v[.valueNode (.parent firstSite537 [.rooted 2,.rooted 1,.rooted 4,.ground 5 (.inline .int)]),
    .valueNode (.parent secondSite537 [.rooted 3,.rooted 1,.rooted 4,.ground 5 (.inline .int)]),
    .namedRow originalEffect539,.namedRow secondOriginalRow539,.namedRow otherEffect539,
    .valueNode (.leaf firstSite537 3 (.inline .int))] : Vector (RowAwareNodeWire539 2 6) 6).get i

theorem the_source_backed_symbolic_topology_retains_three_separate_actual_effect_names539 :
    checkRowAwareTable539 sourceWithDifferentRowVertices539 positions537 differentRowTopology539 differentRowWires539 = true := by
  decide +kernel

theorem typed_row_readback_is_not_a_claim_that_the_row_is_empty539 :
    (readOriginalNamedRow539 sourceWithDifferentRowVertices539 positions537 secondOriginalRow539).isSome = true ∧
    (readNativeSiteWire537 sourceWithDifferentRowVertices539 positions537 secondSite537
      |>.bind (fun args => args.args[0]?.map (fun arg =>
        checkGroundLeaf537 sourceWithDifferentRowVertices539 arg (.rowUpperEmpty 13 0)))) = some false := by
  decide +kernel

def oldFixtureModelWithDifferentRowVertices539 (rows : RowAssignment539) : Model :=
  ⟨fun name => (if name = 13 then fittedCycleTy537 else recursiveValueAt537 name,rows name),fun _ => none,
    fun name => if name = 1 then some sameNumberLeft537 else
      if name = 5 then some secondLowerWithDifferentRow539 else
      if name = 2 ∨ name = 6 then some right else none⟩

theorem any_allowed_rich_row_assignment_preserves_a_full_old_fitting_model_here539
    (rows : RowAssignment539) (h : Common.rowLe (rows 5) (rows 13)) :
    Fits sourceWithDifferentRowVertices539 (oldFixtureModelWithDifferentRowVertices539 rows) := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro atom got
    change atom ∈ [.rowLe (.var 5) (.var 13)] at got
    cases List.mem_singleton.mp got
    exact h
  · intro _ bad; cases bad
  · intro item got
    change item ∈ [sameNumberRaw537,secondNominalWithDifferentRow539,rawLeaf] at got
    simp only [List.mem_cons,List.not_mem_nil,or_false] at got
    rcases got with rfl|rfl|rfl
    · exact existing_kernel_recursive_block_is_equivalent_to_its_one_step_unfolding537
    · exact existing_kernel_recursive_block_is_equivalent_to_its_one_step_unfolding537
    · exact ⟨CommonNominalFullCarrier.subtype_refl _,CommonNominalFullCarrier.subtype_refl _⟩
  · intro _ bad; cases bad
  · intro o source
    change o ∈ [{lo with endpoint := sameNumberLeft537},hi,
      ⟨5,secondDemand537.occurrence,secondLowerWithDifferentRow539⟩,
      ⟨6,secondDemand537.occurrence,right⟩] at source
    simp only [List.mem_cons,List.not_mem_nil,or_false] at source
    rcases source with rfl|rfl|rfl|rfl <;> rfl

def equalActualRows539 : RowAssignment539 := fun _ k => k = markerOccurrence539

def separatedActualRows539 : RowAssignment539 := fun n k => n = 13 ∧ k = markerOccurrence539

theorem the_same_real_source_has_one_equal_nonempty_model_and_one_separating_row_model539 :
    Fits sourceWithDifferentRowVertices539 (oldFixtureModelWithDifferentRowVertices539 equalActualRows539) ∧
    Fits sourceWithDifferentRowVertices539 (oldFixtureModelWithDifferentRowVertices539 separatedActualRows539) ∧
    equalActualRows539 5 markerOccurrence539 ∧ equalActualRows539 5 = equalActualRows539 13 ∧
    separatedActualRows539 5 ≠ separatedActualRows539 13 := by
  refine ⟨any_allowed_rich_row_assignment_preserves_a_full_old_fitting_model_here539 _
      (Common.rowLe_refl _),
    any_allowed_rich_row_assignment_preserves_a_full_old_fitting_model_here539 _ ?_,
    rfl,rfl,?_⟩
  · intro _ present
    have bad : 5 = 13 := present.1
    cases bad
  · intro contra
    have yes : separatedActualRows539 13 markerOccurrence539 := ⟨rfl,rfl⟩
    rw [←contra] at yes
    have impossible : 5 = 13 := yes.1
    cases impossible

end Yulang.G21OriginalKind535.Actual.Cyclic537
