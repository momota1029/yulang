import Yulang.I144PositiveSearchControlsC694
open Yulang.I144 C693 C694
open C693.GroundSchema.Plus
#print axioms record_field_head
#print axioms record_field_tail
#print axioms findField
#print axioms fieldOne
#print axioms fstOne
#print axioms sndOne
#print axioms verifySearch
#print axioms actual_search_entire_view
#print axioms search_credit_decreases
#print axioms search_refuses_to_classify
#print axioms Search.traverse_stable
#print axioms Search.assignments_stable
#print axioms verify_search_stable
#print axioms success_does_not_depend_on_extra_credit
#print axioms explored_failure_stable
#print axioms Search.traverse_settles
#print axioms Search.assignments_settle
#print axioms Search.final_tail
#print axioms verify_search_finite
#print axioms search_stabilizes_at_finite_credit
#print axioms searched_failure_persists_for_all_credit
#print axioms Chain.is_typed
#print axioms Chain.input_typed
#print axioms inspect_miss_exact
#print axioms miss_means_no_more_in_catalogue
#print axioms SearchControls.solved_extremal_one_scheme
#print axioms SearchControls.shared_variable_is_typed_but_retains_prior
#print axioms SearchControls.empty_budget_cannot_change_result
#guard (probeSearch 2 1 UniformRelayControls.input).2.isNone
#guard (probeSearch 2 2 UniformRelayControls.input).2.isSome
#guard (runGroundSearch (n := 1) 2 2 UniformRelayControls.input).plans.length == 1
#guard !(runGroundSearch (n := 1) 2 2 UniformRelayControls.input).rejects
#guard (probeSearch 2 3 (ExtremalControls.input 1)).2.isNone
#guard (probeSearch 2 4 (ExtremalControls.input 1)).2.isSome
#guard (probeSearch 2 19 (ExtremalControls.input 1)).1 == 15
#guard (runGroundSearch (n := 1) 2 4 (ExtremalControls.input 1)).plans.length == 1
#guard (probeSearch 2 1 RelayControls.input).2.isSome
#guard (inspect 2 3 (ExtremalControls.input 1)).stopped
#guard (inspect 0 12 UniformRelayControls.input).missed
#guard (inspect 2 10 Controls.badCall).missed
#guard (runGroundSearch (n := 1) 2 10 Controls.badCall).rejects
#guard Chain.testedDepths.all Chain.meetsThreshold
#guard (runGroundSearch (n := 1) 2 18 (Chain.input 8)).plans.length == 1
#guard (probeSearch 2 0 SearchControls.branchField).2.isSome
#guard (probeSearch 2 0 SearchControls.missingArm).2.isNone
#guard (probeSearch 2 0 SearchControls.pairBranch).2.isSome
