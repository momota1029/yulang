import IncrementalAnchor669

namespace Dots.I134.C669
open Dots.I134.C668 Dots.I134.C666 Dots.I134.C667 Yulang.Effects Yulang.RowFlowSchemes

variable {n : Nat} {Fam Op Arg : Type} [DecidableEq Fam] [DecidableEq Op] [DecidableEq Arg]

def incrementalFlat (flat : FlatProblem n)
    (old : Fin n → Row (OperationKey Fam Op Arg))
    (t : Fin n) (row : Row (OperationKey Fam Op Arg)) :
    Fin n → Row (OperationKey Fam Op Arg) :=
  @incrementalCeiling (Fin n) (Occurrence (OperationKey Fam Op Arg)) inferInstance
    (Reaches flat) (reachDec flat) old t row

theorem finite_ceiling_has_local_update (flat : FlatProblem n)
    (palette : Row (OperationKey Fam Op Arg))
    (fixed : Fin n → Option (Row (OperationKey Fam Op Arg)))
    (display : Fin n → Row (EffectKey Fam Arg)) (t : Fin n) (row : Row (OperationKey Fam Op Arg))
    (free : fixed t = none) :
    finiteCeiling flat palette (addAnchor fixed t row) display =
      incrementalFlat flat (finiteCeiling flat palette fixed display) t row := by
  letI : DecidableRel (Reaches flat) := reachDec flat
  funext i
  exact incremental_ceiling_exact palette familyOccurrence (List.finRange n) (by simp)
    (Reaches flat) fixed display t row free i

def validateLocalUpdate (problem : Problem n)
    (old : Fin n → Row (OperationKey Fam Op Arg))
    (fixed : Fin n → Option (Row (OperationKey Fam Op Arg)))
    (display : Fin n → Row (EffectKey Fam Arg)) (t : Fin n) (row : Row (OperationKey Fam Op Arg)) : Bool :=
  let flat := flatten problem
  let r := incrementalFlat flat old t row
  supported problem && checkFlat flat r && checkPrescribed (addAnchor fixed t row) r &&
    checkImage familyOccurrence display r

theorem incremental_validation_equals_full_recomputation (problem : Problem n)
    (palette : Row (OperationKey Fam Op Arg))
    (fixed : Fin n → Option (Row (OperationKey Fam Op Arg)))
    (display : Fin n → Row (EffectKey Fam Arg)) (t : Fin n) (row : Row (OperationKey Fam Op Arg))
    (free : fixed t = none) :
    validateLocalUpdate problem (finiteCeiling (flatten problem) palette fixed display) fixed display t row =
      validateCeiling problem palette (addAnchor fixed t row) display := by
  simp [validateLocalUpdate,validateCeiling,finite_ceiling_has_local_update _ _ _ _ _ _ free]

theorem incremental_validation_exact (problem : Problem n)
    (palette : Row (OperationKey Fam Op Arg))
    (fixed : Fin n → Option (Row (OperationKey Fam Op Arg)))
    (display : Fin n → Row (EffectKey Fam Arg)) (t : Fin n) (row : Row (OperationKey Fam Op Arg))
    (free : fixed t = none) (supportedSyntax : supported problem = true) :
    validateLocalUpdate problem (finiteCeiling (flatten problem) palette fixed display) fixed display t row = true ↔
    ∃ v, BoundedRows palette v ∧
      Models (rowAlgebra (OperationKey Fam Op Arg)) problem v ∧
      Extends (addAnchor fixed t row) v ∧ Projects familyOccurrence display v := by
  rw [incremental_validation_equals_full_recomputation _ _ _ _ _ _ free]
  exact greatest_solver_validation_iff _ _ _ _ supportedSyntax

#print axioms finite_ceiling_has_local_update
#print axioms incremental_validation_equals_full_recomputation
#print axioms incremental_validation_exact

end Dots.I134.C669
