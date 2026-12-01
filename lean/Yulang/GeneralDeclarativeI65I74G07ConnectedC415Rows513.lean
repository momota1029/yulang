import Yulang.GeneralDeclarativeI65I74G07DisconnectedAliasChainControl512

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511

open GeneralDeclarativeHead320 (Equation Models)
open GeneralNominalCommonBridge (Assignment)
open CommonNominalFullCarrier (Ty record subtype_refl Equivalent)

def connectedAliasStart513 : Nat → Nat
  | 0 => 1
  | n+1 => 100+n

def connectedAliasRows513 (count : Nat) : List Equation :=
  (List.range count).map fun i => ⟨connectedAliasStart513 i,.variable (100+i)⟩

def connectedPaddedOrdinary513 (count : Nat) : Raw511 :=
  {paddedOrdinary512 4096 with equations := (paddedOrdinary512 4096).equations ++ connectedAliasRows513 count}

def connectedTypedAssignment513 : Assignment := fun n =>
  if 100 ≤ n then ((.base .int : Ty),Common.rowEmpty) else originalPaddedC415Assignment512 n

private theorem connected_chain_slot_has_its_written_int_value513 (n : Nat) :
    (connectedTypedAssignment513 (100+n)).1 = .base .int := by
  unfold connectedTypedAssignment513
  rw [ite_eq_left (by omega : 100 ≤ 100+n)]

private theorem connected_chain_left_slot_has_its_written_int_value513 (n : Nat) :
    (connectedTypedAssignment513 (connectedAliasStart513 n)).1 = .base .int := by
  cases n with
  | zero => rfl
  | succ i => exact connected_chain_slot_has_its_written_int_value513 i

theorem the_genuinely_connected_authored_chain_has_an_ordinary_model_for_every_length513 (n : Nat) :
    Models (connectedPaddedOrdinary513 n) connectedTypedAssignment513 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a impossible
    cases impossible
  · intro a impossible
    cases impossible
  · intro row used
    change row ∈ (paddedOrdinary512 4096).equations ++ connectedAliasRows513 n at used
    rcases List.mem_append.mp used with prior|fresh
    · change row ∈ [rootRow,xRow,yRow,tailRow,splitRow,⟨4100,.variable 4100⟩] at prior
      simp only [List.mem_cons,List.not_mem_nil,or_false] at prior
      rcases prior with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨subtype_refl _,subtype_refl _⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp fresh
      change Equivalent (connectedTypedAssignment513 (connectedAliasStart513 i)).1
        (connectedTypedAssignment513 (100+i)).1
      rw [connected_chain_slot_has_its_written_int_value513,connected_chain_left_slot_has_its_written_int_value513]
      exact ⟨subtype_refl _,subtype_refl _⟩

theorem each_connected_control_location_has_a_genuine_original_raw_alias_to_the_int_field513
    (n i : Nat) (inside : i < n) :
    GeneralDeclarativeLowerKnown321.Alias (connectedPaddedOrdinary513 n) 1 (100+i) := by
  have step (k : Nat) (present : k < n) :
      GeneralDeclarativeLowerKnown321.Alias (connectedPaddedOrdinary513 n) (connectedAliasStart513 k) (100+k) :=
    .forward (List.mem_append_right _ (List.mem_map.mpr ⟨k,List.mem_range.mpr present,rfl⟩))
  induction i with
  | zero => exact step 0 inside
  | succ k ih => exact .trans (ih (Nat.lt_of_succ_lt inside)) (step (k+1) inside)

theorem connected_control_has_nonreflexive_edges_and_is_not_erased_by_trim513 (n : Nat) :
    (connectedAliasRows513 n).all (fun row => !isWrittenReflexiveAlias512 row) = true := by
  apply List.all_eq_true.mpr
  intro row h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  have apart : connectedAliasStart513 i ≠ 100+i := by
    cases i with
    | zero => decide
    | succ k =>
      change 100+k ≠ 100+(k+1)
      omega
  simp [isWrittenReflexiveAlias512,beq_eq_false_iff_ne.mpr apart]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511
