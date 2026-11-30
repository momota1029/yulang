import Yulang.GeneralDeclarativeI65I74G12FourPositionalFixture526
import Yulang.GeneralDeclarativeI65I74G12DefaultFootprint526

namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture

open ResidualScope508 (actualWriteEquation509)
open CommonNominalFullCarrier (Ty nominal)

theorem same_name_in_two_ordinals_of_the_four_argument_role_reads_one_type_but_two_targets526 (m : I72.Model) :
    let hugeTy := nominal 5 [Sum.inr (m.assignment 22).2,Sum.inl (m.assignment 42).1]
    actualWriteEquation509 m expectedDistantDefaultFirst526 = some (91,hugeTy) ∧
    actualWriteEquation509 m expectedDistantDefaultMiddle526 = some (92,(m.assignment 32).1) ∧
    actualWriteEquation509 m expectedDistantDefaultLast526 = some (90,hugeTy) :=
  ⟨rfl,rfl,rfl⟩

theorem the_other_projection_at_either_used_position_does_not_affect_the_four_argument_default526
    (a b : I72.Model) (row : (a.assignment 22).2 = (b.assignment 22).2)
    (value : (a.assignment 42).1 = (b.assignment 42).1) :
    actualWriteEquation509 a expectedDistantDefaultFirst526 =
      actualWriteEquation509 b expectedDistantDefaultFirst526 ∧
    actualWriteEquation509 a expectedDistantDefaultLast526 =
      actualWriteEquation509 b expectedDistantDefaultLast526 := by
  rw [(same_name_in_two_ordinals_of_the_four_argument_role_reads_one_type_but_two_targets526 a).1,
    (same_name_in_two_ordinals_of_the_four_argument_role_reads_one_type_but_two_targets526 b).1,
    (same_name_in_two_ordinals_of_the_four_argument_role_reads_one_type_but_two_targets526 a).2.2,
    (same_name_in_two_ordinals_of_the_four_argument_role_reads_one_type_but_two_targets526 b).2.2,
    row,value]
  exact ⟨rfl,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526.Fixture
