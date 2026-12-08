import Yulang.I144PendingWitnessC695
import Yulang.I144ConcreteWitnessControlsC695
import Yulang.I144BoundedWitnessStabilityC695
open Yulang.I144 C695
#print axioms Concrete.row_support_exact
#print axioms Concrete.row_join_least
#print axioms Concrete.upper_exact_of_code
#print axioms Concrete.union_least_of_reified
#print axioms Concrete.pointwise_frame_support
#print axioms Concrete.emitted_after_residual
#print axioms Concrete.assembleEnvelope
#print axioms Bounded.original_candidates_retained
#print axioms Bounded.verify
#print axioms Bounded.credit_bounded
#print axioms Bounded.verify_finite
#print axioms Bounded.probe_stabilizes
#print axioms Bounded.success_persists
#print axioms Bounded.exhausted_catalogue_stays_empty
#print axioms Shadow.certify
#print axioms Shadow.attachment_same_shadow
#print axioms Shadow.inspect_same_entry
#print axioms Shadow.evidence_actual_without_resolving
def witnessed (credit : Nat) (guided : Bool) (i : Yulang.I142.C677.Input s) :=
  match Shadow.inspect (n := 1) 4 credit guided i with
  | .witnessed _ _ => true
  | _ => false
#guard witnessed 79 true NestedFinite.input
#guard !(witnessed 78 true NestedFinite.input)
#guard !(Concrete.probe 4 256 NestedFinite.input).2.isSome
#guard (Bounded.probe 4 3 true Controls.invariant).2.isSome
#guard !(Bounded.probe 4 23 false Controls.invariant).2.isSome
#guard (Bounded.probe 4 24 false Controls.invariant).2.isSome
#guard !(witnessed 256 true Controls.earlyReturned)
#guard !(witnessed 256 true Controls.invariant)
#guard !(witnessed 256 true Controls.contradictionCall)
#guard (Shadow.inspect (n := 1) 4 79 true NestedFinite.input).shadow.view.remaining.isSome
#guard (Shadow.inspect (n := 1) 4 79 true NestedFinite.input).shadow.view.plans.isEmpty
#guard !(Shadow.inspect (n := 1) 4 79 true NestedFinite.input).shadow.view.rejects
