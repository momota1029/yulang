import Yulang.GeneralDeclarativeI65I74SurfaceA2I120Fixture626
import Yulang.GeneralDeclarativeI65I74SurfaceA2I120Reverse626
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119ChildBodyWire623

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

#print axioms I120.scoped_canonical_literal_terminal_release_holds626
#print axioms I120.scoped_literal_terminal_forward626
#print axioms I120.scoped_literal_terminal_reverse626
#print axioms I120.realized_literal_has_authored626
#print axioms I120.decoded_and_realized_are_canonical626
#print axioms I120.decoder_produces_lexical_file626
#print axioms I120.completed_file_shape626
#print axioms I120.positive_exact_receipt626
#print axioms I120.c623_exact_bytes_fail_authored626
#print axioms C623Body.exact_declared_wire_rejected623
#print axioms C623Body.frozen_positive_has_counterexample
#print axioms canonical_original_byte_ingress_holds623
#print axioms post_write_ground_replay623
#print axioms ground_scope_has_no_actual_positive_return
#print axioms bound_cannot_solve_as_equality

example : ∃ w, ExactReleaseWire622 exFile exClaim exReference w ∧
    checkOriginal positiveBytes 15 exClaim w = true :=
  I120.fixed_target_applies_to_positive626 I120.scoped_canonical_literal_terminal_release_holds626

example : CanonicalSource C623Body.positiveBytes C623Body.exFile 15 ∧
    (∀ x, ¬ I120.AuthoredCompletedRelease120 C623Body.exFile 15 C623Body.exClaim x) ∧
    checkOriginal C623Body.positiveBytes 15 C623Body.exClaim C623Body.exactCounterWire623 = false :=
  ⟨C623Body.positive_original_canonical,I120.c623_mutation_fails_authored626,
    C623Body.all_wires_rejected _⟩

example := rejects_forged_completion positive_assembled_bytes622
example := rejects_other_issuer positive_assembled_bytes622
example := rejects_stale_grant positive_assembled_bytes622
example := rejects_replaced_write_address positive_assembled_bytes622
example := rejects_prewrite_value positive_assembled_bytes622
example := rejects_nonedge_return positive_assembled_bytes622
example := rejects_empty_return positive_assembled_bytes622
example := rejects_one_way_alias positive_assembled_bytes622
