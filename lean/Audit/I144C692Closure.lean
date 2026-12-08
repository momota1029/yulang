import Yulang.I144GeneralizationPruneC692
import Yulang.I144PrunedReplayC692
import Yulang.I144DirectFamilyCertificateC692
import Yulang.I144FamilyReceiptsC692
import Yulang.I144ClauseCountC692
import Yulang.I144NestedClosedC692
import Yulang.I144TinyClosedC692
import Yulang.I144LambdaChainC692
import Yulang.I144ReplayBudgetC692
import Yulang.I144NestedInhabitationC692
import Yulang.I144PolyEtaC692
import Yulang.I144AliasWitnessC692
import Yulang.I144AliasReturnC692
import Yulang.I144AliasEntryC692
import Yulang.I144AliasControlsC692
import Yulang.I144AliasDepthC692
import Yulang.I144AliasValidationC692
import Yulang.I144AliasValidationControlsC692
import Yulang.I144AliasRejectionC692
import Yulang.I144AliasBoundaryC692
import Yulang.I144NestedWitnessLexicalC692

#print axioms Yulang.I144.C692.Prune.code_exact
#print axioms Yulang.I144.C692.Prune.same_models
#print axioms Yulang.I144.C692.Prune.actual_optimized_nested
#print axioms Yulang.I144.C692.Prune.actual_nested_model_same
#print axioms Yulang.I144.C692.DirectFamilyCertificate.closes
#print axioms Yulang.I144.C692.DirectFamilyCertificate.one_replay_scheme
#print axioms Yulang.I144.C692.DirectFamilyCertificate.replay_empty_of_no_typing
#print axioms Yulang.I144.C692.FamilyReceipts.nested_actual_clause
#print axioms Yulang.I144.C692.FamilyReceipts.nested_clause_certified
#print axioms Yulang.I144.C692.FamilyReceipts.nested_pool_nonsplitting
#print axioms Yulang.I144.C692.FamilyReceipts.tiny_good_actual_clause
#print axioms Yulang.I144.C692.FamilyReceipts.tiny_good_certified
#print axioms Yulang.I144.C692.FamilyReceipts.tiny_good_nonsplitting
#print axioms Yulang.I144.C692.FamilyReceipts.tiny_bad_actual_clause
#print axioms Yulang.I144.C692.FamilyReceipts.tiny_bad_certified
#print axioms Yulang.I144.C692.ClauseCount.product_count
#print axioms Yulang.I144.C692.ClauseCount.core_exact
#print axioms Yulang.I144.C692.ClauseCount.branches_exact
#print axioms Yulang.I144.C692.ClauseCount.nested_original_count
#print axioms Yulang.I144.C692.ClauseCount.nested_pruned_count
#print axioms Yulang.I144.C692.NestedClosed.at_bool_inhabited
#print axioms Yulang.I144.C692.NestedClosed.one_local
#print axioms Yulang.I144.C692.NestedClosed.replay_after_optimization
#print axioms Yulang.I144.C692.NestedClosed.actual_boundary
#print axioms Yulang.I144.C692.NestedClosed.actual_principal
#print axioms Yulang.I144.C692.TinyClosed.actual_tiny
#print axioms Yulang.I144.C692.TinyClosed.replay_actual
#print axioms Yulang.I144.C692.TinyClosed.chosen_boundary
#print axioms Yulang.I144.C692.TinyClosed.tiny_good_typable
#print axioms Yulang.I144.C692.TinyClosed.actual_tiny_principal
#print axioms Yulang.I144.C692.TinyClosed.wrong_payload_no_result
#print axioms Yulang.I144.C692.TinyClosed.actual_tiny_mutation_empty
#print axioms Yulang.I144.C692.LambdaChain.comp_count
#print axioms Yulang.I144.C692.LambdaChain.mono_lookup_count
#print axioms Yulang.I144.C692.LambdaChain.identity_count
#print axioms Yulang.I144.C692.LambdaChain.prune_identity_count
#print axioms Yulang.I144.C692.LambdaChain.original_count
#print axioms Yulang.I144.C692.LambdaChain.pruned_count
#print axioms Yulang.I144.C692.LambdaChain.normalisation_sizes
#print axioms Yulang.I144.C692.ReplayBudget.size_exact
#print axioms Yulang.I144.C692.ReplayBudget.within
#print axioms Yulang.I144.C692.ReplayBudget.over
#print axioms Yulang.I144.C692.ReplayBudget.cannot_count
#print axioms Yulang.I144.C692.ReplayBudget.pending_preserves
#print axioms Yulang.I144.C692.ReplayBudget.nested_original_one_budget
#print axioms Yulang.I144.C692.ReplayBudget.nested_pruned_one_budget
#print axioms Yulang.I144.C692.NestedInhabitation.send_at_center
#print axioms Yulang.I144.C692.NestedInhabitation.real_source_at_every_center
#print axioms Yulang.I144.C692.NestedInhabitation.optimized_residual_at_every_center
#print axioms Yulang.I144.C692.PolyEta.forward_body
#print axioms Yulang.I144.C692.PolyEta.all_typings
#print axioms Yulang.I144.C692.PolyEta.binding_typings
#print axioms Yulang.I144.C692.AliasWitness.alias_binds
#print axioms Yulang.I144.C692.AliasEntry.scheme_exact
#print axioms Yulang.I144.C692.AliasEntry.actual_principal
#print axioms Yulang.I144.C692.AliasEntry.actual_exact
#print axioms Yulang.I144.C692.AliasEntry.missing_keeps_residual
#print axioms Yulang.I144.C692.AliasControls.actual_symbolic_nested
#print axioms Yulang.I144.C692.AliasControls.actual_all_centers_principal
#print axioms Yulang.I144.C692.AliasControls.actual_inhabited_at_every_center
#print axioms Yulang.I144.C692.AliasControls.twice_compiles
#print axioms Yulang.I144.C692.AliasControls.twice_compiled_exact
#print axioms Yulang.I144.C692.AliasControls.two_picks_allowed
#print axioms Yulang.I144.C692.AliasControls.distinct_choices_shared_capture
#print axioms Yulang.I144.C692.AliasControls.effectful_twice_actual
#print axioms Yulang.I144.C692.AliasControls.effectful_twice_principal
#print axioms Yulang.I144.C692.AliasControls.effectful_two_picks
#print axioms Yulang.I144.C692.AliasControls.effectful_read
#print axioms Yulang.I144.C692.AliasControls.effectful_int_centers_no_params
#print axioms Yulang.I144.C692.AliasDepth.compile_depth
#print axioms Yulang.I144.C692.AliasDepth.arity_exact
#print axioms Yulang.I144.C692.AliasDepth.alias_adds_no_parameter
#print axioms Yulang.I144.C692.Finite.AliasGate.actual_selection
#print axioms Yulang.I144.C692.Finite.AliasGate.checked_source
#print axioms Yulang.I144.C692.Finite.AliasGate.Controls.positive_checked
#print axioms Yulang.I144.C692.Finite.AliasGate.Controls.wrong_center_unsuitable
#print axioms Yulang.I144.C692.Finite.AliasGate.Controls.actual_without_choices_pending
#print axioms Yulang.I144.C692.Finite.AliasGate.Controls.checked_readback
#print axioms Yulang.I144.C692.AliasRejection.residual_reject_safe
#print axioms Yulang.I144.C692.AliasRejection.reject_safe
#print axioms Yulang.I144.C692.AliasRejection.actual_rejection_sound
#print axioms Yulang.I144.C692.AliasRejection.unrelated_select_keeps_pending
#print axioms Yulang.I144.C692.AliasBoundary.typed_non_forwarding_rhs
#print axioms Yulang.I144.C692.AliasBoundary.typed_call
#print axioms Yulang.I144.C692.AliasBoundary.declaratively_inhabited
#print axioms Yulang.I144.C692.AliasBoundary.shape_admitted
#print axioms Yulang.I144.C692.AliasBoundary.actual_pending
#print axioms Yulang.I144.C692.AliasBoundary.preserved_models
#print axioms Yulang.I144.C692.AliasBoundary.real_remaining_gap
#print axioms Yulang.I144.C692.NestedWitnessLexical.lexical_body
#print axioms Yulang.I144.C692.NestedWitnessLexical.witness_result
#print axioms Yulang.I144.C692.NestedWitnessLexical.lexical_with_argument_witness
#print axioms Yulang.I144.C692.NestedWitnessLexical.lexical_two_witnesses
#print axioms Yulang.I144.C692.NestedWitnessLexical.formation_at_bottom
#print axioms Yulang.I144.C692.NestedWitnessLexical.formation_witnesses
#print axioms Yulang.I144.C692.NestedWitnessLexical.hetero_body_compiled
#print axioms Yulang.I144.C692.NestedWitnessLexical.hetero_body_at
#print axioms Yulang.I144.C692.NestedWitnessLexical.hetero_body_ready

#print axioms Yulang.I144.C692.Finite.AliasGate.Controls.nested_at_bool_checked
#print axioms Yulang.I144.C692.Finite.AliasGate.Controls.nested_int_capture_unsuitable_at_same_bool
#print axioms Yulang.I144.C692.Finite.AliasGate.Controls.unsuitable_does_not_empty_same_world

namespace Yulang.I144.C692.Finite.AliasGate.Controls

#guard (chosen (s := 1) C692.ValidationControls.atBool AliasControls.effectfulInput plan picks).label == "witness checked"
#guard (chosen (s := 1) C692.ValidationControls.atInt AliasControls.effectfulInput plan picks).label == "witness unsuitable"

end Yulang.I144.C692.Finite.AliasGate.Controls

namespace Yulang.I144.C692
#guard NestedClosed.actualNested.label == "checked"
#guard (TinyClosed.chosenTiny .int).label == "empty here"
end Yulang.I144.C692
