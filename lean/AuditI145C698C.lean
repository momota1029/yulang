import Yulang.I145ExactLexicalLetC698
import Yulang.I145LexicalDataVisitC698
import Yulang.I145ExactLambdaC698
import Yulang.I145LexicalLambdaVisitC698
import Yulang.I145LambdaPublicC698
import Yulang.I145LambdaExecutedC698
open Yulang.I145.C697.Emitter
open Yulang.I144.C690.Controls (send one)
open Yulang.I145.C698.Relation.Executed
#print axioms Yulang.I145.C698.Relation.row_rename_identity
#print axioms Yulang.I145.C698.Relation.ty_rename_identity
#print axioms Yulang.I145.C698.Relation.code_rename_identity
#print axioms Yulang.I145.C698.Relation.move_empty_interval
#print axioms Yulang.I145.C698.Relation.reuse_without_allocation
#print axioms Yulang.I145.C698.Relation.env_empty
#print axioms Yulang.I145.C698.Relation.env_cons
#print axioms Yulang.I145.C698.Relation.mono_slot
#print axioms Yulang.I145.C698.Relation.exact_pure_floor
#print axioms Yulang.I145.C698.Relation.pure_slot
#print axioms Yulang.I145.C698.Relation.lookup_slot
#print axioms Yulang.I145.C698.Relation.filter_cheap_exact
#print axioms Yulang.I145.C698.Relation.pure_let_at
#print axioms Yulang.I145.C698.Relation.lexical_visit_exact
#print axioms Yulang.I145.C698.Relation.source_lambda_reads_raw
#print axioms Yulang.I145.C698.Relation.ordinary_quantified_lambda_at
#print axioms Yulang.I145.C698.Relation.frame_at
#print axioms Yulang.I145.C698.Relation.applied_frame_at
#print axioms Yulang.I145.C698.Relation.decoded_slot_update
#print axioms Yulang.I145.C698.Relation.mono_environment
#print axioms Yulang.I145.C698.Relation.captures_unchanged
#print axioms Yulang.I145.C698.Relation.monomorphic_capture_context
#print axioms Yulang.I145.C698.Relation.actual_lambda_parts
#print axioms Yulang.I145.C698.Relation.actual_lambda_has_frame
#print axioms Yulang.I145.C698.Relation.lexically_opened_body
#print axioms Yulang.I145.C698.Relation.lexical_lambda_frame
#print axioms Yulang.I145.C698.Relation.lexical_lambda_public_code
#print axioms Yulang.I145.C698.Relation.collect_pass_absent
#print axioms Yulang.I145.C698.Relation.fold_pass_absent
#print axioms Yulang.I145.C698.Relation.lambda_pass_absent
#print axioms Yulang.I145.C698.Relation.absent_allNeeds
#print axioms Yulang.I145.C698.Relation.only_allocated
#print axioms Yulang.I145.C698.Relation.instantiated_lambda_ledger
#print axioms Yulang.I145.C698.Relation.checked_lexical_lambda
#print axioms Yulang.I145.C698.Relation.Executed.send_uses_data
#print axioms Yulang.I145.C698.Relation.Executed.send_opened
#print axioms Yulang.I145.C698.Relation.Executed.real_send_checked
#print axioms Yulang.I145.C698.Relation.Executed.real_send_resumed
#print axioms Yulang.I145.C698.Relation.Executed.real_send_all_models
#print axioms Yulang.I145.C698.Relation.Executed.saved_value_body_grammar
#print axioms Yulang.I145.C698.Relation.Executed.saved_value_body_exact
#guard (FiniteAdapter.checkedPreview send.table send.ast).isSome
#guard (FiniteAdapter.checkedPreview ([] : Table 0) one.body).isSome
#guard (FiniteAdapter.checkedPreview ([] : Table 0) (.lam savedValueBody)).isSome
