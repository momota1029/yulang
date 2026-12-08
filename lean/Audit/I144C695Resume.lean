import Yulang.I144ActualResumeControlsC695
open Yulang.I144 C695
open C690.Fragment (Program)
#print axioms makeReceipt
#print axioms ground_returned_unchanged
#print axioms ground_refusal_unchanged
#print axioms preserved_residual_from_actual
#print axioms authentic_ground
#print axioms authentic
#print axioms refusal_sound
#print axioms typed_no_ban
#print axioms actual_resume
#print axioms fixed_principal
#print axioms fixed_exact
#print axioms genuine_handoff_models
#print axioms Controls.origin_readback
#print axioms Controls.invariant_control
#print axioms Controls.arrow_control
#print axioms Controls.unsupported_is_typed
#print axioms Controls.unsupported_control
#guard Controls.beforeTag Controls.invariant == "deferred"
#guard Controls.afterTag Controls.invariant == "resumed"
#guard (run (Program.ground (n := 1) Controls.invariant)).plans.length == 1
#guard Controls.beforeTag Controls.arrow == "deferred"
#guard Controls.afterTag Controls.arrow == "resumed"
#guard (run (Program.ground (n := 1) Controls.arrow)).plans.length == 1
#guard Controls.beforeTag Controls.unsupported == "deferred"
#guard (run (Program.ground (n := 1) Controls.unsupported)).remaining.isSome
#guard !(run (Program.ground (n := 1) Controls.unsupported)).rejects
#guard Controls.beforeTag Controls.earlyReturned == "returned"
#guard Controls.afterTag Controls.earlyReturned == "kept"
#guard Controls.beforeTag Controls.contradictionCall == "deferred"
#guard (run (Program.ground (n := 1) Controls.contradictionCall)).rejects
