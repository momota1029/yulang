import Yulang.GeneralDeclarativeI65I74G21AuthoredRowCorrelationBoundary539

set_option maxHeartbeats 20000000
set_option maxRecDepth 26000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537

open GeneralDeclarativeI65 (Model Fits)
open GeneralDeclarativeWitnessDeclaredState357 (Value)
open CommonRoleRegularGraph (successors)

theorem all_models_of_the_old_authored_correlation_satisfy_the_explicit_additional_row_edge539
    {m : Model} (fit : Fits sourceWithAnAuthoredRowCorrelation539 m) :
    Fits forcedRichRowsState539 m := by
  have agree := authored_views_can_force_row_equality_not_entailed_by_the_ordinary_atom_slice539.2 m fit
  refine ⟨⟨⟨⟨?_,fit.1.1.1.2⟩,fit.1.1.2⟩,?_⟩,fit.2⟩
  · intro atom present
    change atom ∈ [.rowLe (.var 5) (.var 13),.rowLe (.var 13) (.var 5)] at present
    rcases List.mem_cons.mp present with rfl|next
    · exact fit.1.1.1.1 _ (List.Mem.head _)
    · cases List.mem_singleton.mp next
      change Common.rowLe (m.assignment 13).2 (m.assignment 5).2
      rw [agree]
      exact Common.rowLe_refl _
  · intro _ impossible
    cases impossible

def withRecoveredAuthoredRow539 (m : Model) : Model :=
  {m with authoredValues := fun index =>
    if index = 51 then (Option.some (⟨31,9,[.inr (m.assignment 5).2]⟩ : Value)) else Option.none}

theorem every_fit_of_the_augmented_ordinary_edges_can_recover_the_actual_shared_authored_view539
    {m : Model} (fit : Fits forcedRichRowsState539 m) :
    Fits sourceWithAnAuthoredRowCorrelation539 (withRecoveredAuthoredRow539 m) ∧
    RowsOfOldModel539 (withRecoveredAuthoredRow539 m) = RowsOfOldModel539 m := by
  have ab : Common.rowLe (m.assignment 5).2 (m.assignment 13).2 :=
    fit.1.1.1.1 _ (List.Mem.head _)
  have ba : Common.rowLe (m.assignment 13).2 (m.assignment 5).2 :=
    fit.1.1.1.1 _ (List.Mem.tail _ (List.Mem.head _))
  have equal := Common.rowLe_antisymm ab ba
  let view : Value := ⟨31,9,[.inr (m.assignment 5).2]⟩
  refine ⟨⟨⟨⟨⟨?_,fit.1.1.1.2⟩,fit.1.1.2⟩,?_⟩,fit.2⟩,rfl⟩
  · intro atom known
    change atom ∈ [.rowLe (.var 5) (.var 13)] at known
    cases List.mem_singleton.mp known
    exact ab
  · intro row member
    change row ∈ [firstRowView539,secondRowView539] at member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨view,rfl,rfl,rfl,rfl⟩
    · cases List.mem_singleton.mp later
      refine ⟨view,rfl,rfl,rfl,?_⟩
      change ([.inr (m.assignment 5).2] : List CommonNominalFullCarrier.Argument) = [.inr (m.assignment 13).2]
      rw [equal]

theorem preserving_the_shared_authored_row_correlation_recovers_the_true_all_fit_return539 :
    SameActualWalkForEveryFit539 sourceWithAnAuthoredRowCorrelation539 differentRowTopology539 0 := by
  obtain ⟨child,present,last,walk,eq⟩ := authentic_mutual_rows_give_the_same_nonempty_return_walk_across_all_fits539
  have sameSuccessors : successors (commonRowGraph539 forcedRichRowsState539 differentRowTopology539) =
      successors (commonRowGraph539 sourceWithAnAuthoredRowCorrelation539 differentRowTopology539) :=
    funext (successors_in_the_row_aware_topology_are_independent_of_row_color_numbers539 differentRowTopology539 _ _)
  change child ∈ successors (commonRowGraph539 forcedRichRowsState539 differentRowTopology539) 0 at present
  change FiniteWorklist.Path (successors (commonRowGraph539 forcedRichRowsState539 differentRowTopology539)) child last at walk
  rw [sameSuccessors] at present walk
  exact ⟨child,present,last,walk,fun _ fit => eq _
    (all_models_of_the_old_authored_correlation_satisfy_the_explicit_additional_row_edge539 fit)⟩

end Yulang.G21OriginalKind535.Actual.Cyclic537
