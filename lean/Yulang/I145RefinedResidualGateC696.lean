import Yulang.I145ActualCodeComparisonC696

namespace Yulang.I145.C696.Structural
open Yulang.I144
open C690.Fragment (Program F)
open C690.Interface (Residual Typed Valuation)
open CommonEffectRequestGeneration (Computation)

theorem candidate_inside_original {i : Program s n} (inside : CandidateF i) : F i := by
  cases i with
  | ground i => exact (Bool.and_eq_true_iff.mp inside).1
  | family i => exact inside

def outsideResidual (i : Program s n) : Option (Residual i) :=
  if boundary i then none else some (C690.EntryPoint.original i)

theorem outside_residual_exact (i : Program s n) (no : ¬ CandidateF i) :
    outsideResidual i = some (C690.EntryPoint.original i) ∧
      ∀ (v : Valuation i) (out : Computation),
        (C690.EntryPoint.original i).Holds v out ↔ Typed i v out := by
  have h : boundary i = false := Bool.eq_false_iff.mpr no
  exact ⟨by simp [outsideResidual,h],C690.Rejection.deferred_models _⟩

theorem mixed_nested_is_preserved :
    outsideResidual C695.NestedFinite.program = some (C690.EntryPoint.original C695.NestedFinite.program) ∧
      ∃ out, (C690.EntryPoint.original C695.NestedFinite.program).Holds () out :=
  let residual := outside_residual_exact _ Controls.declared_exclusions.1
  ⟨residual.1,let ⟨out,known⟩ := C695.NestedFinite.input_typed
    ⟨out,(residual.2 () out).mpr known⟩⟩

#guard (C695.FamilyHandoff.Joined (Yulang.I145.C696.Controls.ground
  Yulang.I145.C696.Controls.badCallee)).rejects

end Yulang.I145.C696.Structural
