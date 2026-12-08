import Yulang.I146AnnotatedCallbackASTC698
import Yulang.I146LocalCallBinderC698
import Yulang.I146GroundRelayLawC698
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly
open Yulang.I144
open C690.Fragment (Program)
#print axioms Yulang.I146.C698.Shared.Assembly.only_stop_compatible
#print axioms Yulang.I146.C698.Shared.Assembly.only_stop_typed_exacts
#print axioms Yulang.I146.C698.Shared.Assembly.only_stop_same_independent_core_type
#print axioms Yulang.I146.C698.Shared.Assembly.only_stop_actual_deferred_assembly
#print axioms Yulang.I146.C698.Shared.Assembly.explicit_callback_all_scope_lengths
#print axioms Yulang.I146.C698.Shared.Assembly.explicit_callback_nonzero_survives
#print axioms Yulang.I146.C698.Shared.Assembly.explicit_callback_wrong_identity_survives
#print axioms Yulang.I146.C698.Shared.Assembly.local_call_abstraction_models
#print axioms Yulang.I146.C698.Shared.Assembly.local_call_obligation_inhabited
#print axioms Yulang.I146.C698.Shared.Assembly.unused_value_with_body_models
#print axioms Yulang.I146.C698.Shared.Assembly.Ground.relay_bool_names
#print axioms Yulang.I146.C698.Shared.Assembly.Ground.request_of_relay
#print axioms Yulang.I146.C698.Shared.Assembly.Ground.authored_relay_request
#guard (auditedDisplay (Program.family (s := 1) explicitStop)).isSome
#guard (auditedDisplay (Program.family (s := 1) noPermission)).isNone
