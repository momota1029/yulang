import Yulang.I144StructuralRecordGapC693

open Yulang.I144.C693.Structural

#print axioms variant
#print axioms computed
#print axioms branch
#print axioms sound
#print axioms safe
#print axioms resume_returns_exact
#print axioms resume_returns_principal
#print axioms absent_keeps_real_residual
#print axioms actual_variant_indexed
#print axioms variant_indexed_principal
#print axioms actual_variant_inhabited
#print axioms Controls.bad_inside
#print axioms Controls.bad_actual_rejection
#print axioms Controls.bad_never_typed
#print axioms Controls.outside
#print axioms Controls.outside_typed
#print axioms Controls.actual_original_residual
#print axioms Controls.outside_exact_residual
#print axioms RecordGap.typed_at_all_centers
#print axioms RecordGap.gap_inside
#print axioms RecordGap.actual_unmodified_residual
#print axioms RecordGap.refute_exact
#print axioms RecordGap.refute_principal

#guard (candidate Yulang.I144.C692.SavedPreview.Remaining.program).answers.length == 1
#guard (candidate Controls.bad).rejects
#guard (!(candidate Controls.outsideTerm).rejects) && (candidate Controls.outsideTerm).answers.isEmpty
#guard (!(candidate RecordGap.program).rejects) && (candidate RecordGap.program).answers.isEmpty
