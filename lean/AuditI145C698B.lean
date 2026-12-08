import Yulang.I145ExactBranchC698
import Yulang.I145ExactRequestC698
import Yulang.I145ExactHandlerC698
import Yulang.I145ExactDataVisitC698
import Yulang.I145DataPublicC698
import Yulang.I145DataExecutedC698
open Yulang.I145.C697.Emitter
open Yulang.I144.C690.Controls (branchPair field)
#print axioms Yulang.I145.C698.Relation.branch_at
#print axioms Yulang.I145.C698.Relation.familySignature_lookup
#print axioms Yulang.I145.C698.Relation.request_at
#print axioms Yulang.I145.C698.Relation.handler_at
#print axioms Yulang.I145.C698.Relation.computed_let_at
#print axioms Yulang.I145.C698.Relation.code_proj
#print axioms Yulang.I145.C698.Relation.code_fixed
#print axioms Yulang.I145.C698.Relation.code_request
#print axioms Yulang.I145.C698.Relation.code_handler
#print axioms Yulang.I145.C698.Relation.data_visit_exact
#print axioms Yulang.I145.C698.Relation.decoder_agrees
#print axioms Yulang.I145.C698.Relation.checked_data_models
#print axioms Yulang.I145.C698.Relation.actual_deferred_data_readback
#print axioms Yulang.I145.C698.Relation.Executed.branch_data
#print axioms Yulang.I145.C698.Relation.Executed.field_data
#print axioms Yulang.I145.C698.Relation.Executed.source_data
#print axioms Yulang.I145.C698.Relation.Executed.source_returned_code
#print axioms Yulang.I145.C698.Relation.Executed.source_actual_resume
#print axioms Yulang.I145.C698.Relation.Executed.source_all_models
#guard (FiniteAdapter.checkedPreview ([] : Table 0) branchPair.body).isSome
#guard (FiniteAdapter.checkedPreview ([] : Table 0) field.body).isSome
