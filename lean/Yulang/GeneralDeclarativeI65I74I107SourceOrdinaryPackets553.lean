import Yulang.GeneralDeclarativeI65I74I107CrossBounds553
import Yulang.GeneralDeclarativeI65I74G20OriginalFacts550
import Yulang.GeneralDeclarativeI65I74G20ActualReport534

set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

namespace Yulang.I107FixedGoals550
open GeneralDeclarativeI65 (State Model Fits)
open CommonRecursiveNominalIntervals (Obligation)
open GeneralDeclarativeWitnessFullIntervals357 (context_derives_ordinary_exact)

abbrev CrossMatrix553 (ws : List OrdinaryWindow553) :=
  Fin ws.length → Fin ws.length → List Nat

def kthWindow553 (ws : List OrdinaryWindow553) (i : Fin ws.length) : OrdinaryWindow553 :=
  ws[i.val]'i.isLt

def crossObligation553 (ws : List OrdinaryWindow553) (i j : Fin ws.length) : Obligation Nat :=
  .value (.ordinary (kthWindow553 ws i).1) (.ordinary (kthWindow553 ws j).2)

def checkSourceCrossMatrix553 (s : State) (lib : G20OrdinarySupply)
    (ws : List OrdinaryWindow553) (packet : CrossMatrix553 ws) : Bool :=
  (List.finRange ws.length).all fun i =>
    (List.finRange ws.length).all fun j => lib.test s (crossObligation553 ws i j) (packet i j)

theorem checkSourceCrossMatrix553_is_exact_for_each_ordered_leaf_receipt
    (s : State) (lib : G20OrdinarySupply) (ws : List OrdinaryWindow553) (packet : CrossMatrix553 ws) :
    checkSourceCrossMatrix553 s lib ws packet = true ↔
      ∀ i j, lib.leaf s (crossObligation553 ws i j) (packet i j) := by
  unfold checkSourceCrossMatrix553
  constructor
  · intro ready i j
    have row := List.all_eq_true.mp ready i (List.mem_finRange i)
    exact (lib.exact _ _ _).mp (List.all_eq_true.mp row j (List.mem_finRange j))
  · intro good
    exact List.all_eq_true.mpr (fun i _ =>
      List.all_eq_true.mpr (fun j _ => (lib.exact _ _ _).mpr (good i j)))

theorem a_checked_source_matrix_yields_the_same_written_union_in_every_fitting_model553
    (s : State) (lib : G20OrdinarySupply) (ws : List OrdinaryWindow553) (packet : CrossMatrix553 ws)
    (checked : checkSourceCrossMatrix553 s lib ws packet = true) (m : Model) (fit : Fits s m) :
    OneTypeForWindows553 m.assignment ws (lowerUnion553 ws) := by
  apply all_cross_bounds_make_the_lower_union_a_common_actual_type553
  intro a ha b hb
  obtain ⟨i,hi,atA⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j,hj,atB⟩ := List.mem_iff_getElem.mp hb
  have leaf := (checkSourceCrossMatrix553_is_exact_for_each_ordered_leaf_receipt s lib ws packet).mp
    checked ⟨i,hi⟩ ⟨j,hj⟩
  have label := lib.valueMeaning s (kthWindow553 ws ⟨i,hi⟩).1 (kthWindow553 ws ⟨j,hj⟩).2
    (packet ⟨i,hi⟩ ⟨j,hj⟩) leaf m fit true
  simpa only [kthWindow553,atA,atB] using (context_derives_ordinary_exact _ _ _ _ _).mp label

theorem no_edge_only_control_can_validate_the_source_matrix_for_the_three_extreme_windows553
    (s : State) (lib : G20OrdinarySupply) (m : Model) (fit : Fits s m)
    (packet : CrossMatrix553 [bottomClosedWindow553,fullWindow553,topClosedWindow553]) :
    checkSourceCrossMatrix553 s lib [bottomClosedWindow553,fullWindow553,topClosedWindow553] packet = false := by
  cases b : checkSourceCrossMatrix553 s lib [bottomClosedWindow553,fullWindow553,topClosedWindow553] packet with
  | false => rfl
  | true =>
    exact False.elim ((the_two_verified_adjacent_invariant_steps_do_not_supply_a_witness_for_all_three553 m.assignment).2.2
      ⟨_,a_checked_source_matrix_yields_the_same_written_union_in_every_fitting_model553 s lib _ packet b m fit⟩)

end Yulang.I107FixedGoals550

namespace Yulang.I107FixedGoals550
namespace OriginalOrdinaryBlock553
open Yulang.G20OriginalEnd534.ActualRawThree

def realWindows553 : List OrdinaryWindow553 :=
  [(.var (loSlot false),.var (hiSlot false)),(.var (loSlot true),.var (hiSlot true))]

def realCrossReceipts553 : CrossMatrix553 realWindows553 :=
  fun i j => [2*i.val+j.val]

theorem the_four_original_diagonal_and_cross_facts_check_but_copying_one_fact_fails553 :
    checkSourceCrossMatrix553 s originalOrdinaryFacts20 realWindows553 realCrossReceipts553 = true ∧
    checkSourceCrossMatrix553 s originalOrdinaryFacts20 realWindows553 (fun _ _ => [0]) = false := by
  decide +kernel

theorem the_original_two_windows_have_the_same_constructed_type_in_a_genuine_fitting_state553 :
    GeneralDeclarativeI65.Fits s fitModel ∧
    OneTypeForWindows553 fitModel.assignment realWindows553 (lowerUnion553 realWindows553) := by
  have fit := current_three_level_sample_has_a_fitting_model_and_no_native_center.1
  exact ⟨fit,a_checked_source_matrix_yields_the_same_written_union_in_every_fitting_model553
    s originalOrdinaryFacts20 realWindows553 realCrossReceipts553
    the_four_original_diagonal_and_cross_facts_check_but_copying_one_fact_fails553.1 fitModel fit⟩

end OriginalOrdinaryBlock553
end Yulang.I107FixedGoals550
