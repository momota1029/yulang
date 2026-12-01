import Yulang.GeneralDeclarativeI65I74G21OriginalFiniteTypedTable537

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (State)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open CommonRoleRegularGraph (successors)
open Yulang.QuotientObservation471 (ReturnsUpToEquality Wire)

def readProperGroundVisit537 (s : State) (pos : Positions p) (table : GraphTable537 n)
    (wires : Fin n → NativeNodeWire537 p n) (root : Fin n) (arg : Nat) :
    Option (Inference.Base × Fin n) := do
  if checkedNativeSourceTable537 s pos table wires then
    match wires root with
    | .leaf .. => none
    | .parent site plans => do
      let full ← readNativeSiteWire537 s pos site
      let operand ← full.args[arg]?
      let (ordinal,b) ← pickRigidOperand537 operand
      let plan ← plans[arg]?
      let (_,target) ← readPlannedEdge537 s table operand plan
      if ordinal = arg ∧ (table target).label = .ground (.valueBase b) then
        pure (b,target)
      else none
  else none

theorem proper_ground_read_requires_the_actual_literal_operand_and_target537
    {s : State} {pos : Positions p} {table : GraphTable537 n} {wires}
    {root : Fin n} {arg b} {target : Fin n}
    (ran : readProperGroundVisit537 s pos table wires root arg = some (b,target)) :
    IndependentNativeTable537 s pos table wires ∧
      (table target).label = .ground (.valueBase b) ∧
    ∃ (site : NativeSiteWire537 p) (plans : List (EdgeWire537 n))
      (full : FullNativeObservation537) (operand : ObservedOperand537),
      wires root = .parent site plans ∧ ExactNativeSiteWire537 s pos site full ∧
      full.args[arg]? = some operand ∧ pickRigidOperand537 operand = some (arg,b) := by
  unfold readProperGroundVisit537 at ran
  split at ran
  · rename_i verified
    split at ran
    · cases ran
    · rename_i site plans own
      obtain ⟨full,read,pending⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨op,get,pending⟩ := Option.bind_eq_some_iff.mp pending
      obtain ⟨⟨i,scalar⟩,picked,pending⟩ := Option.bind_eq_some_iff.mp pending
      obtain ⟨wire,_,pending⟩ := Option.bind_eq_some_iff.mp pending
      obtain ⟨⟨kind,to⟩,_,final⟩ := Option.bind_eq_some_iff.mp pending
      change (if i = arg ∧ (table to).label = .ground (.valueBase scalar) then
        some (scalar,to) else none) = some (b,target) at final
      split at final
      · rename_i agreement
        cases Option.some.inj final
        exact ⟨native_table_checker_is_sound_and_complete_for_the_scoped_original_graph537.mp verified,
          agreement.2,site,plans,full,op,own,
          full_native_observation_is_exact_without_dropping_any_original_slot537.mp read,
          get,agreement.1 ▸ picked⟩
      · cases final
  · cases ran

theorem selected_ground_rigid_child_cannot_supply_a_return_in_the_scoped_graph537
    {s : State} {pos : Positions p} {table : GraphTable537 n} {wires}
    {root target : Fin n} {arg b}
    (ran : readProperGroundVisit537 s pos table wires root arg = some (b,target)) :
    ¬ ReturnsUpToEquality table.graph target := by
  have scalar := (proper_ground_read_requires_the_actual_literal_operand_and_target537 ran).2.1
  rintro ⟨child,edge,_,_,_⟩
  have description : table.graph target = .scalar (groundColorCode537 (.valueBase b)) := by
    simp [GraphTable537.graph,sortedToGraph537,scalar,SortedNode537.node]
  simp [successors,description] at edge

theorem accepted_proper_ground_operand_has_only_negative_exact_quotient_packets537
    {s : State} {pos : Positions p} {table : GraphTable537 n} {wires}
    {root target : Fin n} {arg b}
    (ran : readProperGroundVisit537 s pos table wires root arg = some (b,target)) :
    (∃ (k : Nat) (w : Wire n k), replayNativeTable537 s pos table wires target w = some false) ∧
    ¬ (∃ (k : Nat) (w : Wire n k), replayNativeTable537 s pos table wires target w = some true) := by
  have checked := (proper_ground_read_requires_the_actual_literal_operand_and_target537 ran).1
  have no := selected_ground_rigid_child_cannot_supply_a_return_in_the_scoped_graph537 ran
  have iff := exact_original_table_with_fixed_root_replays_its_scoped_quotient_return537 checked target
  exact ⟨iff.2.mpr no,fun h => no (iff.1.mp h)⟩

end Yulang.G21OriginalKind535
