import Yulang.GeneralDeclarativeI65I74G21KnownPlaceOutcome546

/-! Closed computations illustrating the public finite-code lemmas. These do
not claim that a source program produces the attached codes. -/
namespace Yulang.G21OriginalKind535.SharedPlace546

def testPlace (x : Nat) : Nat := if x ≤ 2 then 7 else 11

def testCode (x : Nat) : Option (ArrowViewCode Nat Nat) :=
  match x with
  | 0 => none
  | 1 => some ⟨4,17,2,2,⟨[1,1,9],[2]⟩⟩
  | 2 => some ⟨4,17,2,2,⟨[9,1],[3]⟩⟩
  | 3 => some ⟨4,17,2,2,⟨[5,7,5],[8]⟩⟩
  | _ => some ⟨4,17,2,2,⟨[7,5],[8,8]⟩⟩

theorem the_same_header_and_types_can_still_have_a_real_outgoing_effect_conflict :
    checkKnownPlaces testPlace testCode [0,1,2] = .no ∧
    checkKnownPlaces testPlace testCode [2,0,1] = .no := by decide

theorem unresolved_earliest_entry_without_a_positive_conflict_stays_unknown :
    checkKnownPlaces testPlace testCode [0,1] = .unknown := by decide

theorem different_finite_lists_agree_when_their_actual_effect_predicates_agree :
    checkKnownPlaces testPlace testCode [3,4] = .yes := by decide

theorem two_different_places_need_not_agree_on_their_fixed_values :
    checkKnownPlaces testPlace testCode [1,3] = .yes := by decide

end Yulang.G21OriginalKind535.SharedPlace546
