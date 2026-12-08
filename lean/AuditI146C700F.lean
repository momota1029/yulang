import Yulang.I146BatchStreamC700
import Yulang.I146OutwardRelocationC700
open Yulang.I146.C700.Batch
open Yulang.I146.C700.NoType
open Yulang.I146.C700.Relocation
#print axioms guarded_use_before_close
#print axioms guarded_use_updates_once
#print axioms no_previous_call_mentions_new_local
#print axioms end_state_formula
#print axioms evaluate_pair_step
#print axioms evaluate_tuple_stream
#print axioms wrong_boolean_impossible
#print axioms permission_cannot_match
#print axioms invalid_sound
#print axioms proves_wrong_guard
#print axioms proves_missing_explicit_permission
#print axioms rewired_call_evaluates_at_narrower_formal
#print axioms rewired_ledger_exact
#print axioms joint_relocation_even_for_negative_inputs
