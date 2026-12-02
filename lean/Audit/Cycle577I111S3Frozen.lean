import Yulang.GeneralDeclarativeI65I74SurfaceS3Boundary577

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.Audit577
open SurfaceA1Goal570.Positive Seed577 Boundary577

/-- Check that the actual cited example simultaneously reaches S1/S2 and
the complete S3 output relation. In particular neither the registry nor
the literal where list is empty, and the old table has four real rows. -/
theorem seed_is_not_a_vacuous_fixture :
    SyntaxScope seedFile ∧ CallAt seedFile 10 seedCall ∧
    (Emit574.emit seedFile 10 = some tape ∧ ExactTape seedFile 10 seedCall tape ∧
      Lower576.lower tape = some typedPrefix ∧ ExactPrefix seedFile 10 seedCall tape typedPrefix) ∧
    ExactStage seedFile 10 seedCall typedPrefix originalStage ∧
    originalStage.registry.length = 4 ∧ originalStage.whereSeeds = [originalWhere] ∧
    (∃ t : PreparedDeclarations463.CheckedTable replayCurrent, t.rows = [a0,a1,a2,a3]) :=
  ⟨seed_scope,seed_call,seed_uses_actual_S1_and_S2,seed_reference_has_exact_stage,
    rfl,rfl,actual_current_has_all_four_checked_rows⟩

#eval (originalStage.registry.map (·.source), originalStage.whereSeeds,
  originalStage.equationSeeds.map (fun e => (e.ordinal,e.tag)),
  originalStage.intervals, (certifiedRows originalStage).map (·.id))
#eval [
  GD1FixedGoal557.verifyPositive558 originalBundle a2 (canonicalWire 2 a2),
  GD1FixedGoal557.verifyPositive558 originalBundle a2 (canonicalWire 1 a2)
]

#print axioms SurfaceS3Goal577
#print axioms seed_uses_actual_S1_and_S2
#print axioms actual_metadata
#print axioms actual_registry_rows
#print axioms actual_certificates
#print axioms actual_certificate_flags
#print axioms actual_old_checked_table
#print axioms actual_where_seeds
#print axioms actual_raw_events
#print axioms seed_reference_has_exact_stage
#print axioms actual_current_has_all_four_checked_rows
#print axioms original_ordinal_is_covered
#print axioms four_actual_callers_apply_frozen_goal
#print axioms duplicate_written_head_is_in_actual_scope
#print axioms same_head_impls_must_keep_both_slots
#print axioms original_duplicate_also_applies_frozen_goal
#print axioms no_check_flag_drops_any_original_source
#print axioms seed_is_not_a_vacuous_fixture
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.Audit577
