import Yulang.GeneralDeclarativeI65I74G21JointTypedRewrites538

set_option maxHeartbeats 20000000
set_option maxRecDepth 26000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537

open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeHead320 (Equation)
open CommonRoleRegularGraph (successors)
open Yulang.QuotientObservation471 (ReturnsUpToEquality)

def extraSecondDefinition538 : Equation :=
  {extraRawDefinition537 with left := 5}

def withBothTypedAlternates538 : State :=
  replaceOrdinary536 withUncoveredAlternative537
    {withUncoveredAlternative537.current.ordinary with
      equations := withUncoveredAlternative537.current.ordinary.equations ++ [extraSecondDefinition538]}

def secondAltWire538 : AlternativeWire537 5 := {exactAltWire537 with rawOrdinal := 4}

def bothAltWires538 (i : Fin 5) : List (AlternativeWire537 5) :=
  if i = 0 then [exactAltWire537] else if i = 1 then [secondAltWire538] else []

theorem two_independent_original_alternative_rows_are_both_read_by_the_same_typed_table538 :
    checkSourceTableWithAlt537 withBothTypedAlternates538 positions537 mixedGraphTable537
      mixedNodeWires537 bothAltWires538 = true ∧
    checkOwnedAlternative537 withBothTypedAlternates538.current.ordinary 1 (exactClass537 1)
      mixedGraphTable537 9 primaryEdges537 exactAltWire537 = true ∧
    checkOwnedAlternative537 withBothTypedAlternates538.current.ordinary 5 (exactClass537 5)
      mixedGraphTable537 9 primaryEdges537 secondAltWire538 = true := by
  decide +kernel

theorem dropping_either_actual_original_row_ticket_prevents_complete_coverage538 :
    checkSourceTableWithAlt537 withBothTypedAlternates538 positions537 mixedGraphTable537
      mixedNodeWires537 (fun i => if i = 0 then [exactAltWire537] else []) = false ∧
    checkSourceTableWithAlt537 withBothTypedAlternates538 positions537 mixedGraphTable537
      mixedNodeWires537 (fun i => if i = 1 then [secondAltWire538] else []) = false := by
  decide +kernel

theorem both_actual_alternates_admit_the_same_old_raw_model_without_claiming_kind_transfer538 :
    Fits withBothTypedAlternates538 actualCyclicModel537 := by
  have fit := different_physical_unfolding_is_still_satisfied_by_the_same_actual_model537
  refine ⟨⟨⟨fit.1.1.1,?_⟩,fit.1.2⟩,fit.2⟩
  intro row found
  change row ∈ withUncoveredAlternative537.current.ordinary.equations ++ [extraSecondDefinition538] at found
  rcases List.mem_append.mp found with prior|later
  · exact fit.1.1.2 row prior
  · cases List.mem_singleton.mp later
    exact existing_kernel_recursive_block_is_equivalent_to_its_one_step_unfolding537

def bothOriginalRewrites538 : SortedGraph537 5 := fun i =>
  if i = 0 ∨ i = 1 then
    .nominal 9 (pairedAlternateTypedEdges538 primaryEdges537 exactAltWire537.childTargets)
  else fixtureSorted538 i

theorem rewiring_two_true_original_equations_is_a_coordinated_typed_rewrite538 :
    JointTypedNominalRewrites538 mixedGraphTable537 bothOriginalRewrites538 := by
  have read := two_independent_original_alternative_rows_are_both_read_by_the_same_typed_table538
  obtain ⟨_,first,_,_,_,_,alignedFirst⟩ :=
    original_alternative_receipt_uses_the_same_owner_and_every_real_operand537 read.2.1
  obtain ⟨_,second,_,_,_,_,alignedSecond⟩ :=
    original_alternative_receipt_uses_the_same_owner_and_every_real_operand537 read.2.2
  intro i
  by_cases atFirst : i = 0
  · subst i
    exact .inr ⟨9,primaryEdges537,first,exactAltWire537.childTargets,rfl,rfl,alignedFirst⟩
  · by_cases atSecond : i = 1
    · subst i
      exact .inr ⟨9,primaryEdges537,second,secondAltWire538.childTargets,rfl,rfl,alignedSecond⟩
    · exact .inl (by simp [bothOriginalRewrites538,fixtureSorted538,atFirst,atSecond])

theorem actual_double_rewrite_moves_the_physical_self_edge_but_preserves_both_scoped_answers538 :
    (0 : Fin 5) ∉ successors mixedGraphTable537.graph 0 ∧
    (1 : Fin 5) ∈ successors mixedGraphTable537.graph 1 ∧
    (0 : Fin 5) ∈ successors (sortedToGraph537 bothOriginalRewrites538) 0 ∧
    (1 : Fin 5) ∉ successors (sortedToGraph537 bothOriginalRewrites538) 1 ∧
    ∀ i,
      (ReturnsUpToEquality (sortedToGraph537 bothOriginalRewrites538) i ↔ ReturnsUpToEquality mixedGraphTable537.graph i) ∧
      (ReturnsUpToEquality (erasedDeclaredGraph538 bothOriginalRewrites538 recursiveState537.modes) i ↔
       ReturnsUpToEquality (erasedDeclaredGraph538 fixtureSorted538 recursiveState537.modes) i) := by
  have live := native_table_checker_is_sound_and_complete_for_the_scoped_original_graph537.mp
    authored_mixed_recursive_nodes_are_closed_in_their_same_typed_table537
  have cells :
      (0 : Fin 5) ∉ successors mixedGraphTable537.graph 0 ∧
      (1 : Fin 5) ∈ successors mixedGraphTable537.graph 1 ∧
      (0 : Fin 5) ∈ successors (sortedToGraph537 bothOriginalRewrites538) 0 ∧
      (1 : Fin 5) ∉ successors (sortedToGraph537 bothOriginalRewrites538) 1 := by decide +kernel
  exact ⟨cells.1,cells.2.1,cells.2.2.1,cells.2.2.2,
    both_scoped_return_predicates_are_stable_under_every_coordinated_typed_rewrite538
      rewiring_two_true_original_equations_is_a_coordinated_typed_rewrite538 live.1
      (independent_native_table_supplies_its_exact_state_registry_at_every_parent538 live)⟩

end Yulang.G21OriginalKind535.Actual.Cyclic537
