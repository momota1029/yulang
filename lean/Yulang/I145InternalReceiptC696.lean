import Yulang.I145StructuralCompilerC696
import Yulang.I145ResidualGateC696

namespace Yulang.I145.C696.Structural
open Yulang.I144
open C690.Fragment (Program)
open C690.Interface (Residual Typed Valuation)
open C693.GroundSchema (Root)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input)
open Core.PresenceGeneration (Comp)

-- This remains an internal packet with semantic guards. It is not an
-- Alternative, and its root guard is not public syntax.
structure InternalReceipt (i : Input s) (r : Residual (Program.ground (n := n) i)) where
  packet : Root i
  built : compileGround i = some packet
  models : ∀ (v : Valuation (Program.ground (n := n) i)) (out : Computation),
    r.Holds v out ↔ ∃ p : packet.Param, packet.check Fin.elim0 () p ∧
      Comp.le Common.model (packet.read Fin.elim0 () p) out

def resumeInternal (i : Input s) (r : Residual (Program.ground (n := n) i)) :
    Option (InternalReceipt i r) :=
  match found : compileGround i with
  | none => none
  | some p => some ⟨p,found,fun v out =>
    (C690.Rejection.deferred_models r v out).trans (C693.GroundSchema.semantic_projection i p out)⟩

theorem any_deferred_compiles_internal (i : Input s) (r : Residual (Program.ground (n := n) i))
    (inside : CandidateF (Program.ground (n := n) i)) :
    ∃ returned : InternalReceipt i r, resumeInternal i r = some returned := by
  obtain ⟨p,ready⟩ := ground_compiles i inside
  refine ⟨⟨p,ready,fun v out =>
    (C690.Rejection.deferred_models r v out).trans (C693.GroundSchema.semantic_projection i p out)⟩,?_⟩
  unfold resumeInternal
  split
  · rename_i miss
    rw [ready] at miss
    contradiction
  · rename_i q yes
    have same : q = p := Option.some.inj (yes.symm.trans ready)
    subst q
    rfl

theorem any_deferred_model_exact (i : Input s) (r : Residual (Program.ground (n := n) i))
    (v : Valuation (Program.ground (n := n) i)) (out : Computation)
    (inside : CandidateF (Program.ground (n := n) i)) :
    ∃ q, resumeInternal i r = some q ∧
      (Typed (Program.ground (n := n) i) v out ↔
        ∃ p : q.packet.Param, q.packet.check Fin.elim0 () p ∧
          Comp.le Common.model (q.packet.read Fin.elim0 () p) out) := by
  obtain ⟨q,ran⟩ := any_deferred_compiles_internal i r inside
  exact ⟨q,ran,(C690.Rejection.deferred_models r v out).symm.trans (q.models v out)⟩

namespace Controls
open Yulang.I145.C696.Controls (ground polyId recordChoice badCallee)

theorem stated_candidates :
    CandidateF (ground C690.Controls.echo) ∧
    CandidateF (ground C690.Controls.both) ∧
    CandidateF (ground C690.Controls.one) ∧
    CandidateF (ground C690.Controls.strip) ∧ CandidateF (ground C690.Controls.strip2) ∧
    CandidateF (ground polyId) ∧ CandidateF (ground recordChoice) ∧
    CandidateF (ground C690.Controls.field) ∧ CandidateF (ground C690.Controls.branchPair) ∧
    CandidateF (ground badCallee) ∧
    CandidateF (Program.family (s := 1) C690.Controls.send) ∧
    CandidateF C692.PolyControls.escaping ∧ CandidateF C693.Structural.RecordGap.program := by
  decide +kernel

theorem declared_exclusions :
    ¬ CandidateF C695.NestedFinite.program ∧
      ¬ CandidateF C694.RepresentativeObstruction.program ∧
      ¬ CandidateF (ground C690.Controls.unionFixture) := by
  decide +kernel

theorem original_nested_stays_internal_residual :
    ∃ r, C695.legacy C695.NestedFinite.program = .deferred r ∧
      (∃ out, r.Holds () out) ∧ ¬ CandidateF C695.NestedFinite.program :=
  ⟨C695.KernelBoundary.exactOriginal,C695.KernelBoundary.actual_begin,
    C695.KernelBoundary.actual_models_nonempty,declared_exclusions.1⟩

theorem echo_becomes_internal_without_shape_recovery :
    ∃ p, compileGround C690.Controls.echo = some p :=
  ground_compiles (n := 1) C690.Controls.echo stated_candidates.1

#guard (compileGround C690.Controls.echo).isSome
#guard (compileGround C690.Controls.field).isSome

end Controls
end Yulang.I145.C696.Structural
