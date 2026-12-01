import Yulang.GeneralDeclarativeI65I74G21RetainValueAtomSplit543
import Yulang.GeneralDeclarativeI65I74G21UnionSimultaneousWitness542
import Yulang.CommonNominalFullConstructors

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (TyTerm RowTerm)
open PresenceNormalForm (Atom)

theorem an_original_arrow_inclusion_decomposes_with_the_actual_argument_and_effect_variance543
    (m : AuthoredAssignment541)
    (a b a' b' : TyTerm Nat) (ra rb ra' rb' : RowTerm Nat) :
    (Atom.tyLe (.arrow a ra b rb) (.arrow a' ra' b' rb')).Holds CommonNominalFullCarrier.model m ↔
      (Atom.tyLe a' a).Holds CommonNominalFullCarrier.model m ∧
      (Atom.rowLe ra' ra).Holds CommonNominalFullCarrier.model m ∧
      (Atom.tyLe b b').Holds CommonNominalFullCarrier.model m ∧
      (Atom.rowLe rb rb').Holds CommonNominalFullCarrier.model m := by
  exact CommonNominalFullCarrier.common_arrow_iff _ _ _ _ _ _ _ _

theorem an_original_pair_inclusion_decomposes_with_two_actual_covariant_values543
    (m : AuthoredAssignment541) (a b a' b' : TyTerm Nat) :
    (Atom.tyLe (.pair a b) (.pair a' b')).Holds CommonNominalFullCarrier.model m ↔
      (Atom.tyLe a a').Holds CommonNominalFullCarrier.model m ∧
      (Atom.tyLe b b').Holds CommonNominalFullCarrier.model m := by
  exact CommonNominalFullCarrier.common_pair_iff _ _ _ _

def actualRowSensitiveArrowAtom543 : Atom Nat :=
  .tyLe (.arrow (.base .unit) .empty (.base .int) (.var 7))
    (.arrow (.base .unit) .empty (.base .int) .empty)

theorem the_row_independent_split_does_not_treat_a_sensitive_arrow_as_a_proved_value_atom543 :
    exactValueRowSplit543 [actualRowSensitiveArrowAtom543] = none := rfl

theorem an_actual_arrow_subtype_can_change_when_only_the_original_row_assignment_changes543 :
    let silent := authoredFlagProbe541 (fun _ => false)
    let active := authoredFlagProbe541 (fun _ => true)
    (∀ n, (silent n).1 = (active n).1) ∧
      actualRowSensitiveArrowAtom543.Holds CommonNominalFullCarrier.model silent ∧
      ¬actualRowSensitiveArrowAtom543.Holds CommonNominalFullCarrier.model active := by
  let silent := authoredFlagProbe541 (fun _ => false)
  let active := authoredFlagProbe541 (fun _ => true)
  refine ⟨fun _ => rfl,?_,?_⟩
  · apply (an_original_arrow_inclusion_decomposes_with_the_actual_argument_and_effect_variance543
      silent (.base .unit) (.base .int) (.base .unit) (.base .int) .empty (.var 7) .empty .empty).mpr
    refine ⟨CommonNominalFullCarrier.subtype_refl _,Common.rowLe_refl _,
      CommonNominalFullCarrier.subtype_refl _,?_⟩
    intro k found
    have bad : false = true := found.1
    cases bad
  · intro below
    have out := (an_original_arrow_inclusion_decomposes_with_the_actual_argument_and_effect_variance543
      active (.base .unit) (.base .int) (.base .unit) (.base .int) .empty (.var 7) .empty .empty).mp below |>.2.2.2
    exact out authoredProbeOccurrence541 ⟨rfl,rfl⟩

end Yulang.G21OriginalKind535
