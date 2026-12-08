import Yulang.I144ConcreteWitnessControlsC695
import Yulang.I144NestedFiniteArmC695
open Yulang.I144 C695
#print axioms Concrete.empty_of_pure
#print axioms Concrete.quote
#print axioms Concrete.no_unproved_latent_erasure
#print axioms Concrete.exact_model
#print axioms Concrete.spell_exact
#print axioms Concrete.QuoteTree.samples
#print axioms Concrete.quoteArrow
#print axioms Concrete.fromObserved
#print axioms Concrete.each_row_below
#print axioms Concrete.each_type_below
#print axioms Concrete.collect
#print axioms Concrete.assemble
#print axioms Concrete.verify
#print axioms Concrete.credit_bounded
#print axioms stamp
#print axioms attach_preserves_view
#print axioms selected_view_eq
#print axioms selected_actual_cert
#print axioms wrong_legacy_status_no_selection
#print axioms Concrete.collect_finite
#print axioms Concrete.verify_finite
#print axioms Concrete.probe_stabilizes
#print axioms Concrete.Controls.stable_found
#print axioms Concrete.Controls.exhausted_catalogue_stays_empty
#print axioms Concrete.Controls.returned_stays_unselected
#print axioms NestedFinite.key_positive
#print axioms NestedFinite.key_negative
#print axioms NestedFinite.tag_rank_independent
#print axioms NestedFinite.unique_tag
#print axioms NestedFinite.a_fresh_tag
#print axioms NestedFinite.cap_argument
#print axioms NestedFinite.target_includes_sample
#print axioms NestedFinite.not_below_target
#print axioms NestedFinite.no_finite_common_target_cover
#print axioms NestedFinite.arm_models
#print axioms NestedFinite.finite_checks_miss
#print axioms NestedFinite.no_static_finite_cover
#print axioms NestedFinite.input_typed
#print axioms NestedFinite.inside
#print axioms NestedFinite.runtime_conditional_keeps
#guard !(Concrete.Controls.selected 2 23 Controls.invariant)
#guard Concrete.Controls.selected 2 24 Controls.invariant
#guard !(Concrete.Controls.selected 2 2 Controls.arrow)
#guard Concrete.Controls.selected 2 3 Controls.arrow
#guard Concrete.Controls.selected 2 24 C694.FinitePreview.Controls.combined
#guard !(Concrete.Controls.selected 2 40 Controls.unsupported)
#guard !(Concrete.Controls.selected 2 10 Controls.earlyReturned)
#guard !(Concrete.Controls.selected 2 10 Controls.contradictionCall)
#guard (Concrete.probe 2 32 Controls.invariant).1 == 8
#guard (Concrete.probe 2 20 Controls.arrow).1 == 17
#guard Controls.beforeTag NestedFinite.input == "deferred"
#guard Controls.afterTag NestedFinite.input == "kept"
#guard (run NestedFinite.program).remaining.isSome
#guard !(run NestedFinite.program).rejects
#guard !(C694.ArrowPilot.supported NestedFinite.input)
