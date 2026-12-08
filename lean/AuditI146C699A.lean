import Yulang.I146LocalDemandSyntaxC699
import Yulang.I146LocalDemandModelsC699
import Yulang.I146HigherLocalLedgerC699
import Yulang.I146LocalClosureControlsC699
open Yulang.I146.C699.Local
open Yulang.I146.C698.Shared.Assembly (discardedOpenCall discardedBad)
open Yulang.I144.C690.Fragment (Program)
#print axioms Yulang.I146.C699.Local.owned_iff
#print axioms Yulang.I146.C699.Local.withheld_iff
#print axioms Yulang.I146.C699.Local.owned_append
#print axioms Yulang.I146.C699.Local.withheld_append
#print axioms Yulang.I146.C699.Local.local_arrow_no_local
#print axioms Yulang.I146.C699.Local.noDemandMentions_iff
#print axioms Yulang.I146.C699.Local.eval_ignores_value
#print axioms Yulang.I146.C699.Local.plug_else
#print axioms Yulang.I146.C699.Local.plug_name_else
#print axioms Yulang.I146.C699.Local.independent_input
#print axioms Yulang.I146.C699.Local.stable_output
#print axioms Yulang.I146.C699.Local.stable_call_pair
#print axioms Yulang.I146.C699.Local.demand_eval
#print axioms Yulang.I146.C699.Local.fits_map
#print axioms Yulang.I146.C699.Local.fits_local_independent
#print axioms Yulang.I146.C699.Local.local_arrow_exact
#print axioms Yulang.I146.C699.Local.ignored_lambda_does_not_erase_its_check
#print axioms Yulang.I146.C699.Local.open_call_source_exact
#print axioms Yulang.I146.C699.Local.open_call_actual_draft
#print axioms Yulang.I146.C699.Local.open_call_result_models
#print axioms Yulang.I146.C699.Local.open_call_exact_checked
#print axioms Yulang.I146.C699.Local.both_preserves_two_locals_and_capture
#print axioms Yulang.I146.C699.Local.negative_closure_still_unselected
#print axioms Yulang.I146.C699.Local.ordinary_family_unchanged
#print axioms Yulang.I146.C699.Local.still_dependent_case_defers
#guard (continuationDisplay (Program.ground (n := 1) discardedOpenCall)).isSome
#guard (continuationDisplay (Program.ground (n := 1) discardedBad)).isNone
#guard (continuationDisplay (Program.ground (n := 1) Yulang.I144.C690.Controls.both)).isSome
#guard (continuationDisplay (Program.ground (n := 1) Yulang.I144.C690.Controls.echo)).isSome
#guard (continuationDisplay (Program.ground (n := 1) Yulang.I144.C690.Controls.strip)).isSome
#guard (continuationDisplay (Program.ground (n := 1) Yulang.I144.C690.Controls.strip2)).isSome
#guard (continuationDisplay (Program.family (s := 1) Yulang.I144.C690.Controls.send)).isSome
#guard (continuationDisplay (Program.family (s := 1) Yulang.I144.C693.Structural.RecordGap.raw)).isSome
#guard (continuationDisplay (Program.family (s := 1) Yulang.I144.C692.PolyControls.escapingInput)).isSome
#guard (continuationDisplay (Program.family (s := 1) Yulang.I146.C698.Shared.Assembly.explicitStop)).isSome
