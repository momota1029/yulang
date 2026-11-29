import Yulang.GeneralDeclarativeI65I74SourceSupplyFiniteProbe502
import Yulang.GeneralDeclarativeI65I74SourceSupplyScalarFixture502

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.ScalarFixture502
open OpenTail414 (spanTailCode494)
open OpenTail414.SpecX4 (fullStrProblem494)

theorem one_signed_source_path_reproduces_the_original_field_but_not_a_different_row_or_label502 :
    runRigidProbe502 fullStrProblem494.old.state.core.current.ordinary.equations (.variable 0)
      [.equation 0,.visit (.field 20)] = some ([.field 20],.variable 1) ∧
    runRigidProbe502 [] (spanTailCode494 20 8) [.visit (.field 20)] =
      some ([.field 20],.primitive (.scalar .int) []) ∧
    runRigidProbe502 fullStrProblem494.old.state.core.current.ordinary.equations (.variable 0)
      [.equation 1,.visit (.field 20)] = none ∧
    runRigidProbe502 fullStrProblem494.old.state.core.current.ordinary.equations (.variable 0)
      [.equation 0,.visit (.field 21)] = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms one_decoded_rigid_step_prepends_its_exact_source_path502
#print axioms finite_rigid_probe_reads_only_its_actual_rows_and_subexpressions502
#print axioms every_independent_rigid_source_path_has_a_finite_ordinal_wire502
#print axioms original_rigid_source_path_iff_its_finite_ordinal_decoder502
#print axioms one_signed_source_path_reproduces_the_original_field_but_not_a_different_row_or_label502

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.ScalarFixture502
