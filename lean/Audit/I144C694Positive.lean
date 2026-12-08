import Yulang.I144PositiveControlsC694
import Yulang.I144PositiveSearchC694
open Yulang.I144 C693 C694
#print axioms eval_close
#print axioms in_enumerate
#print axioms length_enumerate
#print axioms choices_exact_when_small
#print axioms RowCode.written_exact
#print axioms Shape.reflect_exact
#print axioms applyOne
#print axioms recordOne
#print axioms requestWith
#print axioms requestOne
#print axioms ReifiedArm.lift
#print axioms reified_extremal_exact
#print axioms arm_env_exact
#print axioms finishHandler
#print axioms verify
#print axioms context_exact
#print axioms frozen_equality
#print axioms eligible_positive
#print axioms actual_full_view
#print axioms Controls.width_one_scheme
#print axioms Controls.bad_original_rejection
#print axioms Controls.below_cut_keeps_view
#print axioms Controls.extremal_is_typed
#print axioms Search.traverse_decreases
#print axioms Search.assignments_first_is_enumerated
#guard (probe 2 C693.GroundSchema.Plus.UniformRelayControls.input).isSome
#guard (runGround (n := 1) 2 C693.GroundSchema.Plus.UniformRelayControls.input).plans.length == 1
#guard !(runGround (n := 1) 2 C693.GroundSchema.Plus.UniformRelayControls.input).rejects
#guard !(probe 0 C693.GroundSchema.Plus.UniformRelayControls.input).isSome
#guard (probe 2 C693.GroundSchema.Plus.RelayControls.input).isSome
#guard (probe 2 C693.GroundSchema.Plus.Controls.input).isSome
#guard !(probe 2 (C693.GroundSchema.Plus.ExtremalControls.input 1)).isSome
#guard !(probe 2 C693.GroundSchema.Plus.Controls.mutated).isSome
#guard (runGround (n := 1) 2 Controls.badCall).rejects
#guard (Search.first (Search.assignments [0,1] 4) 3).2.isNone
#guard (Search.first (Search.assignments [0,1] 4) 4).2.isSome
