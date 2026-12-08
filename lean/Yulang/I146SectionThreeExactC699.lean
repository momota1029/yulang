import Yulang.I146SharedStrategyConservationC699
import Yulang.I146NormalizedScalarC699
import Yulang.I146CommonFamilyAssemblyTestsC698

/-! The eight requested positives are all checked under one actual
dispatcher and compared with all source outcomes, not just isSome.
These comparisons are regressions at the required inputs, not a new
definition of the supported source fragment. -/
namespace Yulang.I146.C699.Local.Seed.Covariant

open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I143.C689
open Yulang.I144
open C690.Fragment (Program)
open C690.Interface (Typed)
open C690.Controls (both echo strip strip2 send)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Draft Port Replays Centers replay_send replay_captured_record replay_escaping_poly
  explicitStop auditedDisplay auditedDraft audited_both_models only_stop_actual_deferred_assembly)
open Yulang.I146.C699.Local.Lexical
open Yulang.I146.C699.Local.Seed (previous_selected_draft_kept)
open Yulang.I146.C698.Shared.Assembly.Ground (draft)

def GroundShownExact (i : Input s) : Prop :=
  ∃ rd : Readback (Port 1), covariantDisplay (.ground i) = some rd ∧
    ∀ out, Declarative i out ↔ ∃ ρ, rd.Up s ρ out

def FamilyShownExact (i : SymbolicEntry.Input n) : Prop :=
  ∃ rd : Readback (Port n), covariantDisplay (.family (s := 1) i) = some rd ∧
    ∀ v out, Typed (Program.family (s := 1) i) v out ↔
      ∃ env : Port n → Computation, Centers v env ∧ rd.Up 1 env out

def CallbackShownExact : Prop :=
  ∃ rd : Readback (Port 1), covariantDisplay (.family (s := 1) explicitStop) = some rd ∧
    ∀ v out, Typed (Program.family (s := 1) explicitStop) v out ↔ ∃ ρ, rd.Up 1 ρ out

theorem previous_ground_first {i : Input s} {d : Draft n}
    (h : normalizedDraft (.ground i) = some d) :
    covariantDraft (.ground (n := n) i) = some d :=
  selected_seed_draft_kept _ _ (previous_selected_draft_kept _ _ h)

theorem family_display_really_identical (i : SymbolicEntry.Input n) :
    covariantDisplay (.family (s := s) i) = auditedDisplay (.family (s := s) i) := rfl

theorem exact_ground_of_draft (i : Input s) (d : Draft 1) (rd : Readback (Port 1))
    (ran : draft (normalizeInput i) = some d)
    (pass : checked d.allowed d.code = some rd) :
    GroundShownExact i := by
  have normDraft : normalizedDraft (.ground i) = some d :=
    by simp [normalizedDraft,Monomorphic.restrictedDraft,ran]
  exact ⟨rd,by simp [covariantDisplay,previous_ground_first normDraft,pass],
    normalized_scalar_checked_principal i d rd ran pass⟩

theorem real_both_exact : GroundShownExact both := by
  obtain ⟨rd,_,shown,_,model⟩ := audited_both_models
  obtain ⟨d,norm,old⟩ : ∃ d, normalizedDraft (Program.ground (n := 1) both) = some d ∧
      auditedDraft (Program.ground (n := 1) both) = some d := ⟨_,rfl,rfl⟩
  have same : covariantDisplay (Program.ground (n := 1) both) = auditedDisplay (Program.ground (n := 1) both) :=
    by simp [covariantDisplay,auditedDisplay,previous_ground_first norm,old]
  exact ⟨rd,same.trans shown,fun out => (model out).1⟩

theorem real_echo_exact : GroundShownExact echo := exact_ground_of_draft _ _ _ rfl rfl
theorem real_strip_exact : GroundShownExact strip := exact_ground_of_draft _ _ _ rfl rfl
theorem real_strip2_exact : GroundShownExact strip2 := exact_ground_of_draft _ _ _ rfl rfl

theorem replayed_family_exact (i : SymbolicEntry.Input n) (existsReplay : Replays i) :
    FamilyShownExact i := by
  obtain ⟨r,rd,_,_,shown,models⟩ := existsReplay
  refine ⟨rd,?_,fun v out => ?_⟩
  · exact (family_display_really_identical i).trans shown
  · exact (C690.Rejection.deferred_models r.before v out).symm.trans (models v out).1

theorem only_stop_callback_exact : CallbackShownExact := by
  obtain ⟨r,rd,_,_,shown,models⟩ := only_stop_actual_deferred_assembly
  exact ⟨rd,(family_display_really_identical explicitStop).trans shown,
    fun v out => (C690.Rejection.deferred_models r.before v out).symm.trans (models v out).1⟩

theorem all_eight_automatic_and_exact :
    GroundShownExact both ∧ GroundShownExact echo ∧ GroundShownExact strip ∧ GroundShownExact strip2 ∧
      FamilyShownExact send ∧ FamilyShownExact C693.Structural.RecordGap.raw ∧
      FamilyShownExact C692.PolyControls.escapingInput ∧ CallbackShownExact :=
  ⟨real_both_exact,real_echo_exact,real_strip_exact,real_strip2_exact,
    replayed_family_exact _ replay_send,replayed_family_exact _ replay_captured_record,
    replayed_family_exact _ replay_escaping_poly,only_stop_callback_exact⟩

end Yulang.I146.C699.Local.Seed.Covariant
