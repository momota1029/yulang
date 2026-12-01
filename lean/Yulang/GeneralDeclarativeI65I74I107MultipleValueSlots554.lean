import Yulang.GeneralDeclarativeI65I74I107SourceOrdinaryPackets553

namespace Yulang.I107FixedGoals550

open Core.PresenceGeneration (TyTerm)
open GeneralDeclarativeI65 (State Model Fits)

variable {n : Nat}

abbrev WindowsBySlot554 (n : Nat) := Fin n → List OrdinaryWindow553

abbrev SourcePacketBySlot554 (ws : WindowsBySlot554 n) :=
  (k : Fin n) → CrossMatrix553 (ws k)

def CommonValuesBySlot554 (m : Assignment550) (ws : WindowsBySlot554 n)
    (types : Fin n → TyTerm Nat) : Prop :=
  ∀ k, OneTypeForWindows553 m (ws k) (types k)

def canonicalValuesBySlot554 (ws : WindowsBySlot554 n) (k : Fin n) : TyTerm Nat :=
  lowerUnion553 (ws k)

def checkSourceSlots554 (s : State) (lib : G20OrdinarySupply) (ws : WindowsBySlot554 n)
    (packets : SourcePacketBySlot554 ws) : Bool :=
  (List.finRange n).all (fun k => checkSourceCrossMatrix553 s lib (ws k) (packets k))

theorem a_common_tuple_exists_iff_every_registered_slot_has_every_cross_bound554
    (m : Assignment550) (ws : WindowsBySlot554 n) :
    (∃ ts, CommonValuesBySlot554 m ws ts) ↔ ∀ k, AllCrossBounds553 m (ws k) := by
  constructor
  · rintro ⟨ts, ht⟩ k
    exact one_common_type_implies_all_cross_bounds_including_the_diagonal553 (ht k)
  · intro hl
    exact ⟨canonicalValuesBySlot554 ws, fun k =>
      all_cross_bounds_make_the_lower_union_a_common_actual_type553 (hl k)⟩

theorem checkSourceSlots554_is_exact_on_all_registered_source_leaves
    (s : State) (lib : G20OrdinarySupply) (ws : WindowsBySlot554 n)
    (packets : SourcePacketBySlot554 ws) :
    checkSourceSlots554 s lib ws packets = true ↔
      ∀ k i j, lib.leaf s (crossObligation553 (ws k) i j) (packets k i j) := by
  unfold checkSourceSlots554
  constructor
  · intro ok k i j
    exact (checkSourceCrossMatrix553_is_exact_for_each_ordered_leaf_receipt _ _ _ _).mp
      (List.all_eq_true.mp ok k (List.mem_finRange k)) i j
  · intro leaves
    exact List.all_eq_true.mpr (fun k _ =>
      (checkSourceCrossMatrix553_is_exact_for_each_ordered_leaf_receipt _ _ _ _).mpr (leaves k))

theorem the_same_written_tuple_works_in_every_model_fitting_the_checked_source554
    (s : State) (lib : G20OrdinarySupply) (ws : WindowsBySlot554 n)
    (packets : SourcePacketBySlot554 ws)
    (ok : checkSourceSlots554 s lib ws packets = true) :
    ∀ m : Model, Fits s m → CommonValuesBySlot554 m.assignment ws (canonicalValuesBySlot554 ws) := by
  intro m fit k
  unfold checkSourceSlots554 at ok
  change OneTypeForWindows553 m.assignment (ws k) (lowerUnion553 (ws k))
  exact a_checked_source_matrix_yields_the_same_written_union_in_every_fitting_model553
    s lib (ws k) (packets k) (List.all_eq_true.mp ok k (List.mem_finRange k)) m fit

theorem an_infeasible_registered_slot_blocks_every_certificate_even_when_other_slots_fit554
    (s : State) (lib : G20OrdinarySupply) (ws : WindowsBySlot554 n)
    (k : Fin n) (m : Model) (fit : Fits s m)
    (bad : ¬ ∃ t, OneTypeForWindows553 m.assignment (ws k) t)
    (packets : SourcePacketBySlot554 ws) :
    checkSourceSlots554 s lib ws packets = false := by
  have noTrue (h : checkSourceSlots554 s lib ws packets = true) : False :=
    bad ⟨canonicalValuesBySlot554 ws k,
      the_same_written_tuple_works_in_every_model_fitting_the_checked_source554 s lib ws packets h m fit k⟩
  cases h : checkSourceSlots554 s lib ws packets with
  | false => rfl
  | true => exact False.elim (noTrue h)

theorem no_registered_slot_is_vacuously_checked554
    (s : State) (lib : G20OrdinarySupply) (ws : WindowsBySlot554 0)
    (packets : SourcePacketBySlot554 ws) : checkSourceSlots554 s lib ws packets = true := rfl

end Yulang.I107FixedGoals550
