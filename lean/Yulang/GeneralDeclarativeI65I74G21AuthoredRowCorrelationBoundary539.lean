import Yulang.GeneralDeclarativeI65I74G21RowFactorizedSource539

set_option maxHeartbeats 22000000
set_option maxRecDepth 26000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537

open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal Value)
open Yulang.QuotientObservation471 (Wire)

def firstRowView539 : AuthoredNominal := ⟨51,31,9,[.row (.var 5)]⟩
def secondRowView539 : AuthoredNominal := ⟨51,31,9,[.row (.var 13)]⟩

def sourceWithAnAuthoredRowCorrelation539 : State :=
  {sourceWithDifferentRowVertices539 with current :=
    {sourceWithDifferentRowVertices539.current with visible := [firstRowView539,secondRowView539]}}

def oneVisibleRowValue539 : Value := ⟨31,9,[.inr (equalActualRows539 5)]⟩

def oldModelWithOneSharedVisibleRow539 : Model :=
  {oldFixtureModelWithDifferentRowVertices539 equalActualRows539 with authoredValues :=
    fun addr => if addr = 51 then (Option.some oneVisibleRowValue539) else Option.none}

theorem the_correlated_visible_frame_has_a_real_old_fit_with_nonempty_rows539 :
    Fits sourceWithAnAuthoredRowCorrelation539 oldModelWithOneSharedVisibleRow539 ∧
    (oldModelWithOneSharedVisibleRow539.assignment 5).2 markerOccurrence539 := by
  have initial := the_same_real_source_has_one_equal_nonempty_model_and_one_separating_row_model539.1
  refine ⟨⟨⟨initial.1.1,?_⟩,initial.2⟩,rfl⟩
  intro v hit
  change v ∈ [firstRowView539,secondRowView539] at hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl <;> exact ⟨oneVisibleRowValue539,rfl,rfl,rfl,rfl⟩

theorem authored_views_can_force_row_equality_not_entailed_by_the_ordinary_atom_slice539 :
    computeRowEqs539 (normalAtoms537 sourceWithAnAuthoredRowCorrelation539) (.named 5) (.named 13) = false ∧
    ∀ m, Fits sourceWithAnAuthoredRowCorrelation539 m →
      (m.assignment 5).2 = (m.assignment 13).2 := by
  refine ⟨by decide +kernel,?_⟩
  intro m fit
  obtain ⟨first,addressA,_,_,argsA⟩ := fit.1.2 firstRowView539 (List.Mem.head _)
  obtain ⟨last,addressB,_,_,argsB⟩ := fit.1.2 secondRowView539 (List.Mem.tail _ (List.Mem.head _))
  have same : first = last := Option.some.inj (addressA.symm.trans addressB)
  have both := argsA.symm.trans ((congrArg Value.arguments same).trans argsB)
  have shape : ([.inr (m.assignment 5).2] : List CommonNominalFullCarrier.Argument) =
      [.inr (m.assignment 13).2] := both
  exact Sum.inr.inj (List.cons.inj shape).1

theorem the_independent_unary_separator_cannot_realize_an_unchecked_correlated_authored_frame539 :
    ¬ RealizesUnarySeparator539 sourceWithAnAuthoredRowCorrelation539 := by
  rintro ⟨m,fit,exact⟩
  have same := authored_views_can_force_row_equality_not_entailed_by_the_ordinary_atom_slice539.2 m fit
  change RowsOfOldModel539 m 5 = RowsOfOldModel539 m 13 at same
  rw [exact] at same
  have yes := (universal_row_equality_is_realized_exactly_in_one_separating_assignment539
    (normalAtoms537 sourceWithAnAuthoredRowCorrelation539) (.named 5) (.named 13)).mp same
  rw [authored_views_can_force_row_equality_not_entailed_by_the_ordinary_atom_slice539.1] at yes
  cases yes

theorem replay_refuses_the_correlated_authored_frame_even_when_the_typed_topology_reads539 :
    checkRowAwareTable539 sourceWithAnAuthoredRowCorrelation539 positions537
      differentRowTopology539 differentRowWires539 = true ∧
    ∀ (k : Nat) (w : Wire 6 k), replayFactoredSourceRows539 sourceWithAnAuthoredRowCorrelation539
      positions537 differentRowTopology539 differentRowWires539 0 w = none := by
  refine ⟨by decide +kernel,?_⟩
  intro k w
  apply replay_factored_source_refuses_to_sign_if_an_authored_frame_could_constrain_row_choices539
  intro frame
  have guard := frame.2
  change [firstRowView539,secondRowView539] = [] at guard
  cases guard

end Yulang.G21OriginalKind535.Actual.Cyclic537
