import Yulang.GeneralDeclarativeI65I74RawK2WireCompleteness496
import Yulang.GeneralDeclarativeI65I74RawK2ExamplesFixture498

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
open GeneralDeclarativeWitnessCycle350 (Wire)
open GeneralDeclarativeDemand320 (Demand)
open IndexedRawCycle496

def actualTwoHopCycleWire496 : Wire :=
  ⟨0,⟨0,.bounds ⟨.constraint 0,.interval 0⟩,33⟩,
    [⟨2,.forward 1,20⟩],.bounds ⟨.interval 0,.constraint 0⟩⟩

def actualTwoHopDemand496 : Demand := ⟨7,[⟨0,5,18⟩],[]⟩

theorem exact_root_cycle_has_the_existing_two_hop_wire_at_its_actual_indices496 :
    GeneralDeclarativeWitnessCycle350.check (aliasThenCycleRows496 true) actualTwoHopDemand496
      actualTwoHopCycleWire496 = true ∧
    GeneralDeclarativeWitnessCycle350.check (aliasThenCycleRows496 true) actualTwoHopDemand496
      {actualTwoHopCycleWire496 with rest := []} = false ∧
    GeneralDeclarativeWitnessCycle350.check (aliasThenCycleRows496 false) actualTwoHopDemand496
      actualTwoHopCycleWire496 = false ∧
    GeneralDeclarativeWitnessCycle350.check (aliasThenCycleRows496 true) actualTwoHopDemand496
      {actualTwoHopCycleWire496 with argument := 1} = false := by decide +kernel

theorem the_nonroot_cycle_has_no_existing_wire_for_the_demanded_root496 :
    ¬ ∃ w : Wire, GeneralDeclarativeWitnessCycle350.check (aliasThenCycleRows496 false) actualTwoHopDemand496 w = true := by
  intro wrong
  have actual := (exact_raw_cycle_decision_iff_existing_checked_wire496 _ _).mpr wrong
  have no : checkRawDemandCycle496 (aliasThenCycleRows496 false) actualTwoHopDemand496 = false :=
    by decide +kernel
  rw [no] at actual
  cases actual

#print axioms raw_bound_has_the_original_indexed_replay496
#print axioms raw_alias_has_checked_wire496
#print axioms raw_structural_hop_has_checked_wire496
#print axioms raw_structural_path_has_checked_wire496
#print axioms exact_raw_cycle_decision_iff_existing_checked_wire496
#print axioms exact_root_cycle_has_the_existing_two_hop_wire_at_its_actual_indices496
#print axioms the_nonroot_cycle_has_no_existing_wire_for_the_demanded_root496
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
