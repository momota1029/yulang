import Yulang.I144DeferralConservationC695
import Yulang.I144StructuralControlsC693
import Yulang.I144BoundaryEvidenceC690

namespace Yulang.I144.C695.Outside
open C690.Fragment (Program F test)
open C690.Interface (Typed)
open Yulang.I142.C677 (Input)
open Yulang.I143.C689

theorem ground_retains (i : Input s) (off : test (Program.ground (n := n) i) = false) :
    run (Program.ground (n := n) i) = .kept (.deferred (C690.EntryPoint.original (.ground i))) := by
  have off0 := (C694.ArrowPilot.ground_test_scope_insensitive (n := n) i).symm.trans off
  simp [run,ground,legacy,C694.ArrowPilot.prepare,off,off0]

theorem union_contra_actual :
    FamilyHandoff.Joined (C690.Controls.ground C690.Controls.unionFixture) =
      .kept (.deferred (C690.EntryPoint.original (C690.Controls.ground C690.Controls.unionFixture))) := by
  exact ground_retains (n := 1) C690.Controls.unionFixture (by decide)

theorem union_contra_retained_model :
    ∃ r : C690.Interface.Residual (C690.Controls.ground C690.Controls.unionFixture),
      (FamilyHandoff.Joined (C690.Controls.ground C690.Controls.unionFixture)).remaining = some r
      ∧ r.Holds () MinimalUnionCounterexample.witness
      ∧ (FamilyHandoff.Joined (C690.Controls.ground C690.Controls.unionFixture)).rejects = false := by
  rw [union_contra_actual]
  let base := C690.EntryPoint.original (C690.Controls.ground C690.Controls.unionFixture)
  exact ⟨base,rfl,(C690.Rejection.deferred_models base () _).mpr MinimalUnionCounterexample.typed,rfl⟩

theorem protect_actual :
    FamilyHandoff.Joined C693.Structural.Controls.outsideTerm =
      .kept (.deferred (C690.EntryPoint.original C693.Structural.Controls.outsideTerm)) := by
  exact FamilyHandoff.out_of_f_keeps _ (by decide)

theorem protect_retained_model (v : C690.Interface.Valuation C693.Structural.Controls.outsideTerm) :
    ∃ r, (FamilyHandoff.Joined C693.Structural.Controls.outsideTerm).remaining = some r
      ∧ r.Holds v C693.Structural.Controls.outsideWitness := by
  rw [protect_actual]
  exact ⟨_,rfl,(C690.Rejection.deferred_models _ _ _).mpr (C693.Structural.Controls.outside_typed v)⟩

end Yulang.I144.C695.Outside
