import Yulang.I144GroundSchemaControlsC693

open Yulang.I144.C693
#print axioms GenericFamily.from_family_semantics
#print axioms GenericFamily.from_family_locals
#print axioms GenericFamily.shift_decode
#print axioms GenericFamily.mono_decode
#print axioms GenericFamily.lookup_decode
#print axioms GenericFamily.var_presence
#print axioms GenericFamily.computed_model
#print axioms GenericFamily.poly_model
#print axioms GenericFamily.lookup
#print axioms GenericFamily.all_locals_same
#print axioms GenericFamily.denied_no_typing
#print axioms GenericFamily.pureValue_purifies
#print axioms GenericFamily.compile_pure_let
#print axioms GenericFamily.zeroHandlers_of_table
#print axioms GenericFamily.variables_bound
#print axioms GenericFamily.covers
#print axioms GenericFamily.root_model
#print axioms GenericFamily.plan_exact
#print axioms GenericFamily.actual_family_plan
#print axioms GenericFamily.actual_all_family_principal
#print axioms GenericFamily.actual_all_family_exact
#print axioms GenericFamily.actual_rejected_safe
#print axioms GenericFamily.keeps_off_family
#print axioms GenericFamily.Controls.previous_record_principal
#print axioms GenericFamily.Controls.batch_independently_typed
#print axioms GenericFamily.Controls.uninhabited_guarded
#print axioms GroundSchema.interpret_schema
#print axioms GroundSchema.schema_zero
#print axioms GroundSchema.generated_covered
#print axioms GroundSchema.semantic_projection
#print axioms GroundSchema.actual_ground_plan
#print axioms GroundSchema.actual_ground_principal
#print axioms GroundSchema.actual_ground_exact
#print axioms GroundSchema.rejects_safe
#print axioms GroundSchema.retains_private_handler
#print axioms GroundSchema.Controls.typed
#print axioms GroundSchema.Controls.actual_schema_used
#print axioms GroundSchema.Controls.local_request_typed
#print axioms GroundSchema.Controls.local_requests_actual_principal
#print axioms GroundSchema.Controls.polymorphic_handler_not_reclassified

#guard (GenericFamily.run GenericFamily.Controls.recordProgram).plans.length == 1
#guard (GenericFamily.run GenericFamily.Controls.batchProgram).plans.length == 1
#guard (GroundSchema.run GroundSchema.Controls.program).plans.length == 1
#guard (GroundSchema.run GroundSchema.Controls.localProgram).plans.length == 1
#guard !(GroundSchema.safeHandlers Yulang.I143.C687.EchoApply.input)
