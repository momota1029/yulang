import Yulang.GeneralDeclarativeI65I74G21CheckedLatticeValueCompiler543

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (TyTerm)
open PresenceNormalForm (Atom)

def polarityLowArrow543 : TyTerm Nat :=
  .arrow (.base .unit) .empty (.base .int) .empty

def polarityHighArrow543 : TyTerm Nat :=
  .arrow (.base .unit) (.var 7) (.base .int) (.var 7)

theorem the_same_actual_assignment_makes_two_effectful_arrows_incomparable543 :
    let m := authoredFlagProbe541 (fun _ => true)
    ¬ holdsOriginalAtom543 (.tyLe polarityLowArrow543 polarityHighArrow543) m ∧
      ¬ holdsOriginalAtom543 (.tyLe polarityHighArrow543 polarityLowArrow543) m := by
  dsimp
  constructor
  · intro below
    have nope := (an_original_arrow_inclusion_decomposes_with_the_actual_argument_and_effect_variance543
      (authoredFlagProbe541 (fun _ => true)) (.base .unit) (.base .int) (.base .unit) (.base .int)
      .empty .empty (.var 7) (.var 7)).mp below |>.2.1
    exact nope authoredProbeOccurrence541 ⟨rfl,rfl⟩
  · intro below
    have nope := (an_original_arrow_inclusion_decomposes_with_the_actual_argument_and_effect_variance543
      (authoredFlagProbe541 (fun _ => true)) (.base .unit) (.base .int) (.base .unit) (.base .int)
      (.var 7) (.var 7) .empty .empty).mp below |>.2.2.2
    exact nope authoredProbeOccurrence541 ⟨rfl,rfl⟩

theorem replacing_an_actual_right_join_with_a_disjunction_is_not_sound_as_an_equivalence543 :
    let m := authoredFlagProbe541 (fun _ => true)
    let a := polarityLowArrow543
    let b := polarityHighArrow543
    let j := TyTerm.union a b
    holdsOriginalAtom543 (.tyLe j (.union a b)) m ∧
      ¬ (holdsOriginalAtom543 (.tyLe j a) m ∨ holdsOriginalAtom543 (.tyLe j b) m) := by
  dsimp
  let m := authoredFlagProbe541 (fun _ => true)
  refine ⟨CommonNominalFullCarrier.subtype_refl _,?_⟩
  rintro (toLow|toHigh)
  · exact the_same_actual_assignment_makes_two_effectful_arrows_incomparable543.2
      ((original_left_value_union_is_exactly_both_directions_to_the_target543 _ _ _ m).mp toLow).2
  · exact the_same_actual_assignment_makes_two_effectful_arrows_incomparable543.1
      ((original_left_value_union_is_exactly_both_directions_to_the_target543 _ _ _ m).mp toHigh).1

theorem replacing_an_actual_left_meet_with_a_disjunction_is_not_sound_as_an_equivalence543 :
    let m := authoredFlagProbe541 (fun _ => true)
    let a := polarityLowArrow543
    let b := polarityHighArrow543
    let j := TyTerm.inter a b
    holdsOriginalAtom543 (.tyLe (.inter a b) j) m ∧
      ¬ (holdsOriginalAtom543 (.tyLe a j) m ∨ holdsOriginalAtom543 (.tyLe b j) m) := by
  dsimp
  let m := authoredFlagProbe541 (fun _ => true)
  refine ⟨CommonNominalFullCarrier.subtype_refl _,?_⟩
  rintro (fromLow|fromHigh)
  · exact the_same_actual_assignment_makes_two_effectful_arrows_incomparable543.1
      ((original_right_value_intersection_is_exactly_both_directions_from_the_source543 _ _ _ m).mp fromLow).2
  · exact the_same_actual_assignment_makes_two_effectful_arrows_incomparable543.2
      ((original_right_value_intersection_is_exactly_both_directions_from_the_source543 _ _ _ m).mp fromHigh).1

end Yulang.G21OriginalKind535
