import Yulang.I146CertifiedLayerAlgebraC700
import Yulang.I146NestedRelocationReadbackC700

/-! Distinguish the proven exact data assembly from a typed but
unadmitted residual and a genuinely impossible source. This file
does not freeze the I-146 exterior. -/
namespace Yulang.I146.C700.Certified

open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Outcome Typed)
open Yulang.I144.C690.EntryPoint (original)
open Yulang.I144.C690.Controls (unionFixture)
open Yulang.I145.C696.Controls (recordChoice)
open Yulang.I146.C700.BoolLedger (wrongGuard)
open Yulang.I143.C689.MinimalUnionCounterexample (witness typed)

theorem data_assembly_actual_branch :
    ∃ scheme ∈ (assembled dataLayer (Program.ground (n := 1) recordChoice)).results,
      ∀ out, Declarative recordChoice out ↔ scheme.Up () out := by
  obtain ⟨p,got,meaning⟩ := assembly_one_scheme dataLayer (Program.ground (n := 1) recordChoice) rfl
  exact ⟨p,got,meaning ()⟩

theorem data_assembly_rejects_nonboolean :
    (assembled dataLayer (Program.ground (n := 1) wrongGuard)).isRejected = true := rfl

theorem data_assembly_keeps_historical_union_residual :
    ∃ r, assembled dataLayer (Program.ground (n := 1) unionFixture) = .deferred r ∧
      r.Holds () witness ∧ (∀ out, r.Holds () out ↔ Declarative unionFixture out) := by
  obtain ⟨r,what,sem⟩ := unknown_typed_is_real_residual dataLayer
    (Program.ground (n := 1) unionFixture) rfl () witness typed
  exact ⟨r,what,(sem () witness).mpr typed,sem ()⟩

theorem adding_a_proved_lane_neither_discards_nor_fabricates_coverage
    (L R : Layer) (input : Program s n) (inside : (L.test input || R.test input) = true) :
    ∃ p ∈ (assembled (combine L R) input).results, ∀ v out, Typed input v out ↔ p.Up v out :=
  assembly_one_scheme (combine L R) input inside

end Yulang.I146.C700.Certified
