import Yulang.GeneralDeclarativeI65I74G21PureRowOriginalLift539

set_option maxHeartbeats 18000000
set_option maxRecDepth 22000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537

open GeneralDeclarativeI65 (State Fits)
open PresenceNormalForm (Atom)

def originalEffect539 : OriginalRowSite539 2 := ⟨firstSite537,0,5⟩
def otherEffect539 : OriginalRowSite539 2 := ⟨firstSite537,2,12⟩
def sameNumberValue539 : OriginalRowSite539 2 := ⟨firstSite537,1,5⟩

def mutualVia539 : List (Atom Nat) :=
  [.rowLe (.var 5) (.var 18),.rowLe (.var 18) (.var 12),
   .rowLe (.var 12) (.var 19),.rowLe (.var 19) (.var 5)]

def nominalWithEqualRows539 : State := stateWithOriginalRows539 mutualVia539

def mutualViaWire539 : RowEqWire539 :=
  ⟨[⟨0,.named 18⟩,⟨1,.named 12⟩],[⟨2,.named 19⟩,⟨3,.named 5⟩]⟩

theorem actual_source_two_hop_equality_does_not_read_the_same_number_value_slot539 :
    checkSourceNamedRowEq539 nominalWithEqualRows539 positions537 originalEffect539 otherEffect539 mutualViaWire539 = true ∧
    checkSourceNamedRowEq539 nominalWithEqualRows539 positions537 sameNumberValue539 otherEffect539 mutualViaWire539 = false ∧
    checkSourceNamedRowEq539 nominalWithEqualRows539 positions537 originalEffect539 otherEffect539
      {mutualViaWire539 with backward := [⟨2,.named 5⟩]} = false := by
  decide +kernel

theorem every_genuine_model_of_the_two_original_rows_agrees_on_their_effect_projection539 :
    ∀ m, Fits nominalWithEqualRows539 m →
      (m.assignment 5).2 = (m.assignment 12).2 := by
  obtain ⟨_,_,_,_,_,_,meaning⟩ := source_row_equality_relates_the_two_real_written_lower_row_terms_in_every_fit539
    actual_source_two_hop_equality_does_not_read_the_same_number_value_slot539.1
  exact meaning

def namedRowsOnly539 (edges : List (Nat × Nat)) : List (Atom Nat) :=
  edges.map fun e => .rowLe (.var e.1) (.var e.2)

theorem plain_named_row_inclusions_have_no_nontyped_ordinary_atoms539 (edges : List (Nat × Nat)) :
    PureAuthoredAtoms539 (namedRowsOnly539 edges) := by
  intro r member
  obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp member
  exact ⟨.named a,.named b,rfl⟩

private theorem constant_named_rows_obey_every_named_row_edge539
    (edges : List (Nat × Nat)) (r : Common.Row) :
    FitsUnaryRowSlice539 (namedRowsOnly539 edges) (fun _ => r) := by
  intro ord x y where'
  have h := List.mem_of_getElem? where'
  obtain ⟨⟨a,b⟩,_,shape⟩ := List.mem_map.mp h
  cases x <;> cases y
  all_goals first | exact Common.rowLe_refl _ | cases shape

theorem the_same_recursively_fitted_source_supports_both_empty_and_nonempty_equal_rows539 :
    Fits nominalWithEqualRows539 (sameFixtureValueWithRows539 (fun _ => Common.rowEmpty)) ∧
    Fits nominalWithEqualRows539 (sameFixtureValueWithRows539 (fun _ k => k = markerOccurrence539)) ∧
    ((sameFixtureValueWithRows539 (fun _ k => k = markerOccurrence539)).assignment 5).2 markerOccurrence539 ∧
    ¬ ((sameFixtureValueWithRows539 (fun _ => Common.rowEmpty)).assignment 5).2 markerOccurrence539 := by
  let edges := [(5,18),(18,12),(12,19),(19,5)]
  exact ⟨arbitrary_unary_row_fits_extend_to_the_actual_mixed_source_value_witness539
        (plain_named_row_inclusions_have_no_nontyped_ordinary_atoms539 edges)
        (constant_named_rows_obey_every_named_row_edge539 edges Common.rowEmpty),
     arbitrary_unary_row_fits_extend_to_the_actual_mixed_source_value_witness539
        (plain_named_row_inclusions_have_no_nontyped_ordinary_atoms539 edges)
        (constant_named_rows_obey_every_named_row_edge539 edges (fun k => k = markerOccurrence539)),
     rfl,fun h => h⟩

def oneWayOriginalRows539 : List (Atom Nat) := namedRowsOnly539 [(5,12)]

def unilateralRows539 : RowAssignment539 := fun n k => n = 12 ∧ k = markerOccurrence539

theorem missing_reverse_relation_has_an_actual_full_fitting_countermodel539 :
    Fits (stateWithOriginalRows539 oneWayOriginalRows539) (sameFixtureValueWithRows539 unilateralRows539) ∧
    ((sameFixtureValueWithRows539 unilateralRows539).assignment 5).2 ≠
      ((sameFixtureValueWithRows539 unilateralRows539).assignment 12).2 := by
  constructor
  · apply arbitrary_unary_row_fits_extend_to_the_actual_mixed_source_value_witness539
      (plain_named_row_inclusions_have_no_nontyped_ordinary_atoms539 [(5,12)])
    intro ord x y edge k hm
    have literal := List.mem_singleton.mp (List.mem_of_getElem? edge)
    have original := Atom.rowLe.inj literal
    have endpoints : x = .named 5 ∧ y = .named 12 := by
      cases x <;> cases y <;> simp_all [RowPoint539.term]
    obtain ⟨rfl,rfl⟩ := endpoints
    have contra : 5 = 12 := hm.1
    cases contra
  · intro same
    have was : unilateralRows539 12 markerOccurrence539 := ⟨rfl,rfl⟩
    change unilateralRows539 5 = unilateralRows539 12 at same
    rw [←same] at was
    have contra := was.1
    cases contra

end Yulang.G21OriginalKind535.Actual.Cyclic537
