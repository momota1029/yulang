import Yulang.GeneralDeclarativeWitnessDeclaredState357
import Yulang.GeneralDeclarativeI65I74G21CarrierLiteralBoundary540

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralNominalCommonBridge (Assignment)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal Value Views Seen)
open CommonNominalFullCarrier (Ty Equivalent)
open Core.PresenceGeneration (TyTerm)
open PresenceNormalForm (Atom)

def authoredLiteralInt540 : TyTerm Nat := .base .int
def authoredDuplicateUnion540 : TyTerm Nat := .union (.base .int) (.base .int)

def authoredLiteralValueView540 : AuthoredNominal := ⟨42,3,9,[.value authoredLiteralInt540]⟩
def authoredUnionValueView540 : AuthoredNominal := ⟨42,3,9,[.value authoredDuplicateUnion540]⟩

theorem the_mutual_value_atoms_hold_but_two_actual_same_slot_views_cannot_coexist540
    (m : Assignment) :
    (Atom.tyLe authoredLiteralInt540 authoredDuplicateUnion540).Holds CommonNominalFullCarrier.model m ∧
    (Atom.tyLe authoredDuplicateUnion540 authoredLiteralInt540).Holds CommonNominalFullCarrier.model m ∧
    ¬ ∃ v : Views, Seen m v authoredLiteralValueView540 ∧ Seen m v authoredUnionValueView540 := by
  have pair := actual_full_carrier_equivalence_does_not_force_literal_value_identity540
  refine ⟨pair.1.1,pair.1.2,?_⟩
  rintro ⟨v,⟨first,firstAt,_,_,firstArgs⟩,⟨last,lastAt,_,_,lastArgs⟩⟩
  change v 42 = some first at firstAt
  change v 42 = some last at lastAt
  have same : first = last := Option.some.inj (firstAt.symm.trans lastAt)
  have eq := firstArgs.symm.trans ((congrArg Value.arguments same).trans lastArgs)
  change ([.inl (.base .int)] : List CommonNominalFullCarrier.Argument) =
    [.inl (.union (.base .int) (.base .int))] at eq
  exact pair.2 (Sum.inl.inj (List.cons.inj eq).1)

end Yulang.G21OriginalKind535
