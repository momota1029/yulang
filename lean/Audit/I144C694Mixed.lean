import Yulang.I144SingleRepresentativeObstructionC694
open Yulang.I144 C693 C694
open C690.Fragment (Program)
#print axioms RelayRefinement.Observe.push
#print axioms RelayRefinement.transfer
#print axioms Mixed.payload_refines
#print axioms Mixed.ordinary_slots
#print axioms Mixed.certificate
#print axioms Mixed.reified_maximum_exact
#print axioms Policy.compileWith_pure_let
#print axioms Policy.chooseWith_covered
#print axioms Policy.coversWith
#print axioms Policy.choose_upstream
#print axioms Policy.compile_upstream
#print axioms Policy.support_mono
#print axioms Policy.mixed_support_includes_old
#print axioms Policy.verifier_upstream
#print axioms Policy.old_probe_exact
#print axioms Policy.budget_with
#print axioms Policy.verify_with_proper
#print axioms Policy.policy_stabilizes_at_finite_credit
#print axioms Policy.mixed_stabilizes
#print axioms Mixed.generated
#print axioms Mixed.inherited
#print axioms Mixed.unsupported_unchanged
#print axioms Mixed.configured_refusal_unchanged
#print axioms Mixed.actual_added
#print axioms Mixed.actual_principal
#print axioms Mixed.actual_exact
#print axioms Mixed.rejects_sound
#print axioms Mixed.Controls.raw_supported
#print axioms Mixed.Controls.raw_one_actual
#print axioms Mixed.Controls.excluded_stays_typed
#print axioms RepresentativeObstruction.encode_exact
#print axioms RepresentativeObstruction.no_representative
#print axioms RepresentativeObstruction.typed
#print axioms RepresentativeObstruction.inside
#print axioms RepresentativeObstruction.actual_old_view
#guard (Mixed.probe 2 2 Mixed.Controls.raw).2.isSome
#guard (Mixed.run 2 2 Mixed.Controls.rawProgram).plans.length == 1
#guard !(Mixed.run 2 2 Mixed.Controls.rawProgram).rejects
#guard [0,1,3,7,15].all (fun n => Mixed.supported (Mixed.Controls.widthAndRaw n))
#guard [0,1,3,7,15].all (fun n => (Mixed.probe 2 2 (Mixed.Controls.widthAndRaw n)).2.isSome)
#guard [0,1,3,7,15].all (fun n =>
  (Mixed.run 2 2 (Program.ground (n := 1) (Mixed.Controls.widthAndRaw n))).plans.length == 1)
#guard !(Mixed.supported Mixed.Controls.Excluded)
#guard !(Mixed.probe 2 40 Mixed.Controls.Excluded).2.isSome
#guard !(Mixed.supported RepresentativeObstruction.input)
#guard !(C693.GroundSchema.Plus.supported Mixed.Controls.raw)
#guard (Mixed.run 2 10 Controls.badProgram).rejects
