import Yulang.I144PolarGuardControlsC695
import Yulang.I144DeferralConservationC695
import Yulang.I144FamilyHandoffControlsC695
open Yulang.I144 C695
open C690.Fragment (Program)
open StructuralTarget StructuralTarget.Controls FamilyHandoff.Controls
#print axioms StructuralTarget.rel_arrow
#print axioms StructuralTarget.Tree.read_below_envelope
#print axioms StructuralTarget.Tree.samples_imply_envelope
#print axioms StructuralTarget.Tree.exact_samples
#print axioms StructuralTarget.Tree.exact_envelope
#print axioms StructuralTarget.Targets.exact_envelope
#print axioms StructuralTarget.Targets.exact_samples
#print axioms StructuralTarget.shadow_guard
#print axioms StructuralTarget.all_arms_aligned
#print axioms StructuralTarget.compile
#print axioms StructuralTarget.compile_exact
#print axioms StructuralTarget.two_worlds_exact
#print axioms StructuralTarget.matchFrame
#print axioms StructuralTarget.matchTargets
#print axioms StructuralTarget.makeShortcut
#print axioms StructuralTarget.positiveGuard
#print axioms StructuralTarget.matched_shadow
#print axioms StructuralTarget.Controls.double_inversion
#print axioms StructuralTarget.Controls.no_single_aligned_world
#print axioms StructuralTarget.Controls.narrow_fails_at_top
#print axioms StructuralTarget.Controls.endpoint_union_tests_but_fails
#print axioms StructuralTarget.Controls.actual_wide_guard
#print axioms StructuralTarget.Controls.actual_shadow_uses_authored_shape
#print axioms StructuralTarget.Demand.exact_samples
#print axioms StructuralTarget.Demand.exact_envelope
#print axioms StructuralTarget.demand_two_worlds
#print axioms StructuralTarget.polarShortcut
#print axioms StructuralTarget.polar_matches_iff_obligation
#print axioms StructuralTarget.Controls.negative_join_all
#print axioms StructuralTarget.Controls.negative_join_shadow
#print axioms FamilyHandoff.actual_first
#print axioms FamilyHandoff.resume_authentic
#print axioms FamilyHandoff.authentic_models
#print axioms FamilyHandoff.fixed_family
#print axioms FamilyHandoff.out_of_f_keeps
#print axioms FamilyHandoff.joined_safe
#print axioms FamilyHandoff.joined_family_exact
#print axioms FamilyHandoff.joined_family_principal
#print axioms FamilyHandoff.joined_ground_exact
#print axioms FamilyHandoff.Controls.current_record_receipt
#print axioms FamilyHandoff.Controls.negative_models_empty
#print axioms FamilyHandoff.Controls.outside_replayed
#print axioms Conservation.ground_from_deferred
#print axioms Conservation.family_from_deferred
#print axioms Conservation.joined_exact_conservation
#print axioms Conservation.no_remaining_is_exact
#print axioms Conservation.remaining_is_the_original
#guard (makeShortcut source wide).isSome
#guard (positiveGuard source wide).isSome
#guard (makeShortcut source narrow).isSome
#guard !(positiveGuard source narrow).isSome
#guard !(makeShortcut source unionOfEnds).isSome
#guard (makeShortcut source (.inter wide wide)).isSome
#guard (positiveGuard source (.inter wide wide)).isSome
#guard !(makeShortcut source (.inter wide unionOfEnds)).isSome
#guard (polarShortcut source negativeJoin).isSome
#guard !(makeShortcut source negativeJoin).isSome
#guard !(polarShortcut source negativeMeet).isSome
#guard (polarShortcut source positiveMeet).isSome
#guard !(polarShortcut source unionOfEnds).isSome
#guard (FamilyHandoff.Joined (Program.family (s := 1) openRecord)).plans.length == 1
#guard (FamilyHandoff.Joined (Program.family (s := 1) openRecord)).remaining.isNone
#guard !(FamilyHandoff.Joined (Program.family (s := 1) openRecord)).rejects
#guard (FamilyHandoff.Joined (Program.family (s := 1) unbound)).remaining.isSome
#guard (FamilyHandoff.Joined (Program.family (s := 1) unbound)).plans.isEmpty
#guard !(FamilyHandoff.Joined (Program.family (s := 1) unbound)).rejects
