import Yulang.GeneralDeclarativeI65I74FixedDeclaredPositiveProtocol505

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarations (Declaration)
open RetainedFull445 (FullProblem)

theorem fixed_positive_wire_accepts_only_the_pinned_cell_and_caller_token505
    {p : FullProblem} {i ord : Nat} {d : Declaration}
    (plan : FixedDeclaredRoster505 p i ord d) (supported : checkFixedDeclaredRoster505 plan = true) :
    readFixedDeclaredPositive505 plan [505,77] i ord d [505,77] = some .rigidMatch ∧
    readFixedDeclaredPositive505 plan [505,77] i ord d [505,78] = none ∧
    readFixedDeclaredPositive505 plan [505,77] (i+1) ord d [505,77] = none ∧
    readFixedDeclaredPositive505 plan [505,77] i (ord+1) d [505,77] = none := by
  exact ⟨by simp [readFixedDeclaredPositive505,supported],
    by simp [readFixedDeclaredPositive505],by simp [readFixedDeclaredPositive505],
    by simp [readFixedDeclaredPositive505]⟩

#print axioms fixed_declared_roster_check_is_exact_for_its_scoped_source_meaning505
#print axioms fixed_declared_positive_decoder_checks_its_exact_scope_and_token505
#print axioms fixed_declared_positive_decoder_implements_the_scoped_original_g05_protocol505
#print axioms accepted_fixed_declared_positive_packet_has_actual_source_and_model_meaning505
#print axioms fixed_declared_match_does_not_overlap_the_exact_scoped_clash505
#print axioms fixed_positive_wire_accepts_only_the_pinned_cell_and_caller_token505

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
