import Yulang.I146CorrelatedLocalSyntaxC699
import Yulang.I146CorrelatedLocalModelsC699
import Yulang.I146CorrelatedClosureDraftC699
import Yulang.I146EscapingCorrelationC699
open Yulang.I146.C699.Local
open Yulang.I144.C690.Fragment (Program)
#print axioms Yulang.I146.C699.Local.close_without_value_unchanged
#print axioms Yulang.I146.C699.Local.close_value_syntax
#print axioms Yulang.I146.C699.Local.stable_meet_eval
#print axioms Yulang.I146.C699.Local.clipped_eval
#print axioms Yulang.I146.C699.Local.clipping_fits
#print axioms Yulang.I146.C699.Local.clipping_existing_value_equiv
#print axioms Yulang.I146.C699.Local.substituted_local
#print axioms Yulang.I146.C699.Local.correlated_arrow_eval
#print axioms Yulang.I146.C699.Local.plug_both_equiv
#print axioms Yulang.I146.C699.Local.correlated_local_exact
#print axioms Yulang.I146.C699.Local.close_with_value_exact
#print axioms Yulang.I146.C699.Local.returning_was_unselected
#print axioms Yulang.I146.C699.Local.no_local_escape_in_capture_input
#print axioms Yulang.I146.C699.Local.still_no_unguarded_self_call
#print axioms Yulang.I146.C699.Local.correlated_family_unchanged
#print axioms Yulang.I146.C699.Local.resPair_mono
#print axioms Yulang.I146.C699.Local.returning_body_models
#print axioms Yulang.I146.C699.Local.returning_lambda_models
#print axioms Yulang.I146.C699.Local.before_returning
#print axioms Yulang.I146.C699.Local.returning_lambda_code
#print axioms Yulang.I146.C699.Local.escaping_actual_draft
#print axioms Yulang.I146.C699.Local.escaping_code_eval
#print axioms Yulang.I146.C699.Local.inner_independent_of_outer
#print axioms Yulang.I146.C699.Local.escaping_source_all_types
#print axioms Yulang.I146.C699.Local.escaping_checked_total
#guard (correlatedDisplay (Program.ground (n := 1) discardedReturning)).isSome
#guard (correlatedDisplay (Program.ground (n := 1) escapingReturning)).isSome
#guard (correlatedDisplay (Program.ground (n := 1) Yulang.I146.C698.Shared.Assembly.discardedBad)).isNone
#guard (correlatedDisplay (Program.ground (n := 1) Yulang.I144.C690.Controls.both)).isSome
