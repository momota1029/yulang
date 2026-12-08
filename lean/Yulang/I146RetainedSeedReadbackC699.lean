import Yulang.I146RetainedSeedModelsC699
import Yulang.I146RetainedCaptureGapC699

/-! Actual source run and all-model readback for the retained seed
example; no ground types are injected as answers. -/
namespace Yulang.I146.C699.Local.Seed

open Core.PresenceGeneration (Comp TyTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Draft Port discardedBad)
open Yulang.I146.C699.Local (outerDependent stillDependent u)

def sharedSeedCode : Draft 1 :=
  let root : Name (Port 1) := .param .argument
  let formal : Name (Port 1) := .param (.site 0)
  let left : Name (Port 1) := .param (.site 1)
  let right : Name (Port 1) := .param (.site 2)
  let d₁ : TyTerm (Name (Port 1)) := .arrow (.var formal) (.var formal) (.var left) (.var left)
  let d₂ : TyTerm (Name (Port 1)) := .arrow (.base .unit) .empty (.var right) (.var right)
  let kept : TyTerm (Name (Port 1)) := .arrow (.var formal) (.var formal) (.var left) (.join (.var root) (.var left))
  ⟨[],.pure (.arrow (.inter d₁ (.inter d₂ .top)) (.var root) (.pair kept (.var right)) (.join (.var root) (.var right)))⟩

theorem actual_shared_seed_draft :
    seedDraft (Program.ground (n := 1) outerDependent) = some sharedSeedCode := rfl

theorem shared_seed_models (ρ : Port 1 → Computation) :
    sharedSeedCode.code.eval Common.model (decode 1 ρ) =
      completion (ρ (.site 0)) (ρ (.site 1)) (ρ (.site 2)) (ρ .argument).2 := by
  unfold completion returned Yulang.I146.C699.Local.resPair Yulang.I145.C697.Arrow.fnValue
    Yulang.I145.C697.Arrow.evalRows
  simp only [Yulang.I145.C697.Emitter.join_empty_left]
  rfl

theorem retained_shared_seed_checked_exact :
    ∃ rd : Readback (Port 1), seedDisplay (Program.ground (n := 1) outerDependent) = some rd ∧
      ∀ out, Declarative outerDependent out ↔ ∃ ρ, rd.Up 1 ρ out := by
  obtain ⟨rd,hit⟩ : ∃ rd, checked sharedSeedCode.allowed sharedSeedCode.code = some rd := ⟨_,rfl⟩
  have models := (checked_contract _ _ _ hit).2.2
  refine ⟨rd,by simp [seedDisplay,actual_shared_seed_draft,hit],fun out => ?_⟩
  refine (retained_capture_source_all out).trans ?_
  constructor
  · rintro ⟨x,p,q,r,upper⟩
    let ρ : Port 1 → Computation
      | .site 0 => x
      | .site 1 => p
      | .site 2 => q
      | .argument => (.bottom,r)
      | _ => u
    exact ⟨ρ,(models 1 ρ out).mpr ((shared_seed_models ρ).symm ▸ upper)⟩
  · rintro ⟨ρ,h⟩
    exact ⟨_,_,_,_,shared_seed_models ρ ▸ (models 1 ρ out).mp h⟩

theorem seed_never_reopens_bad_monomorphic_draft :
    seedDisplay (Program.ground (n := 1) Monomorphic.bad) = none := rfl

theorem seed_never_skips_malformed_unused_draft :
    seedDisplay (Program.ground (n := 1) discardedBad) = none := rfl

theorem previous_selected_draft_kept (input : Program s n) (d : Draft n)
    (h : Lexical.normalizedDraft input = some d) :
    seedDraft input = some d := by
  cases input with
  | ground i => simp [seedDraft,h]
  | family i => exact h

end Yulang.I146.C699.Local.Seed
