import Yulang.I146UnusedValueNormalizationC699
import Yulang.I146MonomorphicRepairControlsC699

/-! Source-exact normalization ahead of the common internal draft.
A discarded independently typable closure need not have a publicly
representable principal type. Its syntax is still checked, and no result
of the existential probe is used as a type in the enclosing expression. -/
namespace Yulang.I146.C699.Local.Lexical

open Core.PresenceGeneration (Comp TyTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Draft Port discardedOpenCall discardedBad)
open Yulang.I146.C699.Local (u collapsed stillDependent open_call_source_exact)

def normalizeInput (i : Input s) : Input s := {i with body := normalize i.declarations i.body}

theorem normalized_declared_models (i : Input s) (out : Computation) :
    Declarative i out ↔ Declarative (normalizeInput i) out :=
  normalization_preserves_source i.declarations i.body _ out

def normalizedDraft : Program s n → Option (Draft n)
  | .ground i => Monomorphic.restrictedDraft (.ground (normalizeInput i))
  | .family i => Monomorphic.restrictedDraft (.family (s := s) i)

def normalizedDisplay (i : Program s n) : Option (Readback (Port n)) := do
  let d ← normalizedDraft i
  checked d.allowed d.code

theorem independent_self_application_normalizes :
    normalizeInput stillDependent = normalizeInput discardedOpenCall := rfl

theorem independent_self_application_source_exact (out : Computation) :
    Declarative stillDependent out ↔ ∃ r e, Comp.le Common.model (collapsed r e) out := by
  refine (normalized_declared_models _ _).trans ?_
  rw [independent_self_application_normalizes]
  exact (normalized_declared_models _ _).symm.trans (open_call_source_exact out)

def normalizedCallCode : Draft 1 :=
  let result : Name (Port 1) := .param (.site 0)
  let cap : Name (Port 1) := .param .argument
  let domain : TyTerm (Name (Port 1)) := .inter (.arrow (.base .unit) .empty (.var result) (.var result)) .top
  ⟨[],.pure (.arrow domain (.var cap) (.var result) (.join (.var cap) (.var result)))⟩

theorem independent_self_application_draft :
    normalizedDraft (Program.ground (n := 1) stillDependent) = some normalizedCallCode := rfl

theorem independent_self_application_checked_exact :
    ∃ rd : Readback (Port 1),
      normalizedDisplay (Program.ground (n := 1) stillDependent) = some rd ∧
      ∀ out, Declarative stillDependent out ↔ ∃ ρ, rd.Up 1 ρ out := by
  obtain ⟨rd,shown⟩ : ∃ rd, checked normalizedCallCode.allowed normalizedCallCode.code = some rd := ⟨_,rfl⟩
  have models := (checked_contract _ _ rd shown).2.2
  have eval (ρ : Port 1 → Computation) :
      normalizedCallCode.code.eval Common.model (decode 1 ρ) = collapsed (ρ (.site 0)) (ρ .argument).2 := rfl
  refine ⟨rd,by simp [normalizedDisplay,independent_self_application_draft,shown],fun out => ?_⟩
  refine (independent_self_application_source_exact out).trans ?_
  constructor
  · rintro ⟨r,e,h⟩
    let ρ : Port 1 → Computation
      | .site 0 => r
      | .argument => (.bottom,e)
      | _ => u
    exact ⟨ρ,(models 1 ρ out).mpr ((eval ρ).symm ▸ h)⟩
  · rintro ⟨ρ,h⟩
    exact ⟨_,_,eval ρ ▸ (models 1 ρ out).mp h⟩

theorem wrong_unused_body_is_not_erased :
    normalizeInput discardedBad = discardedBad ∧
      normalizedDisplay (Program.ground (n := 1) discardedBad) = none := ⟨rfl,rfl⟩

theorem monomorphic_counterexample_is_not_erased :
    normalizeInput Monomorphic.bad = Monomorphic.bad ∧
      normalizedDisplay (Program.ground (n := 1) Monomorphic.bad) = none := ⟨rfl,rfl⟩

theorem needed_value_let_is_not_erased : normalizeInput Monomorphic.throughValueLet = Monomorphic.throughValueLet := rfl

theorem family_draft_unchanged (i : Yulang.I143.C689.SymbolicEntry.Input n) :
    normalizedDraft (Program.family (s := s) i) = Monomorphic.restrictedDraft (Program.family (s := s) i) := rfl

#guard (normalizedDisplay (Program.ground (n := 1) Yulang.I144.C690.Controls.both)).isSome
#guard (normalizedDisplay (Program.ground (n := 1) Yulang.I144.C690.Controls.echo)).isSome
#guard (normalizedDisplay (Program.ground (n := 1) Yulang.I144.C690.Controls.strip)).isSome
#guard (normalizedDisplay (Program.ground (n := 1) Yulang.I144.C690.Controls.strip2)).isSome
#guard (normalizedDisplay (Program.family (s := 1) Yulang.I144.C690.Controls.send)).isSome
#guard (normalizedDisplay (Program.family (s := 1) Yulang.I144.C693.Structural.RecordGap.raw)).isSome
#guard (normalizedDisplay (Program.family (s := 1) Yulang.I144.C692.PolyControls.escapingInput)).isSome
#guard (normalizedDisplay (Program.family (s := 1) Yulang.I146.C698.Shared.Assembly.explicitStop)).isSome

end Yulang.I146.C699.Local.Lexical
