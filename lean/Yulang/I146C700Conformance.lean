import Yulang.I146CertifiedLayerControlsC700

/-! Carry the eight I-146 comparisons through the current common
checked view. The actual annotated callback resumes the same original
packet and still reads one shared tail at any row arity. -/
namespace Yulang.I146.C700.Conformance

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I143.C689
open Yulang.I144
open C690.Fragment (Program)
open C690.Controls (both echo strip strip2 send)
open C690.Interface (Typed)
open C695 (Receipt)
open C695.FamilyHandoff (run start)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Centers explicitStop)
open Yulang.I146.C699.Local.Seed.Covariant (GroundShownExact FamilyShownExact CallbackShownExact all_eight_automatic_and_exact)
open Yulang.I146.C699.Local.ClosedHigher (unified_preserves_covariant
  checked_annotated_callback_replays_with_uniform_head_tail)
open Yulang.I146.C700.Profile (DataSlice sourceProfile dataFirst dataReadback actual_data_first_total_exact)

def GroundExact (i : Input s) : Prop :=
  ∃ r : Readback (Port 1), dataFirst (.ground i) = some r ∧
    ∀ out, Declarative i out ↔ ∃ env, r.Up s env out

def FamilyExact (i : SymbolicEntry.Input n) : Prop :=
  ∃ r : Readback (Port n), dataFirst (.family (s := 1) i) = some r ∧
    ∀ v out, Typed (Program.family (s := 1) i) v out ↔
      ∃ env : Port n → Computation, Centers v env ∧ r.Up 1 env out

theorem preserve_ground_exact (i : Input s) (old : GroundShownExact i) : GroundExact i := by
  by_cases inScope : sourceProfile i = true
  · exact actual_data_first_total_exact i (show DataSlice i from inScope)
  · obtain ⟨r,ran,models⟩ := old
    have now := Wide.keeps_previous_view _ _ (ProductCapture.keeps_previous_display _ _
      (BoolLedger.constrained_keeps_existing _ _ (unified_preserves_covariant _ _ ran)))
    exact ⟨r,by simp [dataFirst,dataReadback,inScope,now],models⟩

theorem family_view_identical (i : SymbolicEntry.Input n) :
    dataFirst (.family (s := s) i) = Yulang.I146.C699.Local.Seed.Covariant.covariantDisplay (.family (s := s) i) :=
  rfl

theorem preserve_family_exact (i : SymbolicEntry.Input n) (old : FamilyShownExact i) : FamilyExact i := by
  obtain ⟨r,shown,all⟩ := old
  exact ⟨r,(family_view_identical i).trans shown,all⟩

theorem callback_real_resume_still_matches :
    ∃ (r : Receipt (Program.family (s := 1) explicitStop)) (rd : Readback (Port 1)),
      start explicitStop = .deferred r.before ∧ run explicitStop = .resumed r ∧
      dataFirst (.family (s := 1) explicitStop) = some rd ∧
      (∀ v out, (r.before.Holds v out ↔ ∃ ρ, rd.Up 1 ρ out) ∧
        (r.plan.Up v out ↔ ∃ ρ, rd.Up 1 ρ out)) ∧
      ∀ arity out,
        (∃ value tail, Comp.le Common.model (saturated [71] (.base .unit,Common.rowEmpty) value .unit tail) out) ↔
        ∃ ρ, rd.Up arity ρ out :=
  checked_annotated_callback_replays_with_uniform_head_tail

theorem eight_examples_currently_through_common_check :
    GroundExact both ∧ GroundExact echo ∧ GroundExact strip ∧ GroundExact strip2 ∧
    FamilyExact send ∧ FamilyExact C693.Structural.RecordGap.raw ∧
    FamilyExact C692.PolyControls.escapingInput ∧
    (∃ r : Readback (Port 1), dataFirst (.family (s := 1) explicitStop) = some r ∧
      ∀ v out, Typed (Program.family (s := 1) explicitStop) v out ↔ ∃ ρ, r.Up 1 ρ out) := by
  obtain ⟨b,e,s,t,send,rec,poly,⟨r,shown,models⟩⟩ := all_eight_automatic_and_exact
  exact ⟨preserve_ground_exact _ b,preserve_ground_exact _ e,preserve_ground_exact _ s,
    preserve_ground_exact _ t,preserve_family_exact _ send,preserve_family_exact _ rec,
    preserve_family_exact _ poly,⟨r,(family_view_identical _).trans shown,models⟩⟩

end Yulang.I146.C700.Conformance
