import Yulang.I146CovariantSeedSourceC699

/-! End-to-end internal readback on the source with a real owned call
and a real outward use of the same monomorphic argument. -/
namespace Yulang.I146.C699.Local.Seed.Covariant

open Core.PresenceGeneration (Comp TyTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Draft discardedBad)
open Yulang.I146.C699.Local (u stillDependent outerDependent)

def clippedSeedCode : Draft 1 :=
  let root : Name (Port 1) := .param .argument
  let raw : Name (Port 1) := .param (.site 0)
  let localResult : Name (Port 1) := .param (.site 1)
  let capture : Name (Port 1) := .param (.site 2)
  let right : Name (Port 1) := .param (.site 3)
  let localCall : TyTerm (Name (Port 1)) := .arrow (.base .unit) .empty (.var localResult) (.var localResult)
  let capReq : TyTerm (Name (Port 1)) := .arrow (.var raw) (.var raw) (.var capture) (.var capture)
  let unitReq : TyTerm (Name (Port 1)) := .arrow (.base .unit) .empty (.var right) (.var right)
  let combined : TyTerm (Name (Port 1)) := .inter (.var raw) (.inter localCall .top)
  let kept : TyTerm (Name (Port 1)) :=
    .arrow combined (.var raw) (.pair (.var localResult) (.var capture))
      (.join (.join (.var raw) (.var localResult)) (.join (.var root) (.var capture)))
  ⟨[],.pure (.arrow (.inter capReq (.inter unitReq .top)) (.var root)
      (.pair kept (.var right)) (.join (.var root) (.var right)))⟩

theorem old_seed_case_cannot_skip_owned_call :
    Seed.seedDraft (Program.ground (n := 1) usedAndPassed) = none := rfl

theorem actual_clipped_seed_draft :
    covariantDraft (Program.ground (n := 1) usedAndPassed) = some clippedSeedCode := rfl

theorem clipped_seed_models (ρ : Port 1 → Computation) :
    clippedSeedCode.code.eval Common.model (decode 1 ρ) =
      entire (ρ (.site 0)) (ρ (.site 1)) (ρ (.site 2)) (ρ (.site 3)) (ρ .argument).2 := by
  unfold entire resultView localClampedArrow localArrow localResult Yulang.I146.C699.Local.resPair
    Yulang.I145.C697.Arrow.fnValue Yulang.I145.C697.Arrow.evalRows
  simp only [Yulang.I145.C697.Emitter.join_empty_left]
  rfl

theorem used_and_passed_checked_exact :
    ∃ rd : Readback (Port 1), covariantDisplay (Program.ground (n := 1) usedAndPassed) = some rd ∧
      ∀ out, Declarative usedAndPassed out ↔ ∃ ρ, rd.Up 1 ρ out := by
  obtain ⟨rd,shown⟩ : ∃ rd, checked clippedSeedCode.allowed clippedSeedCode.code = some rd := ⟨_,rfl⟩
  have meaning := (checked_contract _ _ _ shown).2.2
  refine ⟨rd,by simp [covariantDisplay,actual_clipped_seed_draft,shown],fun out => ?_⟩
  refine (used_and_passed_source_exact out).trans ?_
  constructor
  · rintro ⟨x,p,q,t,r,upper⟩
    let ρ : Port 1 → Computation
      | .site 0 => x
      | .site 1 => p
      | .site 2 => q
      | .site 3 => t
      | .argument => (.bottom,r)
      | _ => u
    exact ⟨ρ,(meaning 1 ρ out).mpr ((clipped_seed_models ρ).symm ▸ upper)⟩
  · rintro ⟨ρ,h⟩
    exact ⟨_,_,_,_,_,clipped_seed_models ρ ▸ (meaning 1 ρ out).mp h⟩

theorem selected_seed_draft_kept (input : Program s n) (d : Draft n)
    (h : seedDraft input = some d) :
    covariantDraft input = some d := by
  cases input with
  | ground i => simp [covariantDraft,h]
  | family i => exact h

def passedCompound : Input 1 := ⟨[],[],.lam
  (.pair (.lam (.pair (.app (.var 0) (.lit .unit))
    (.app (.var 1) (.pair (.var 0) (.lit .unit))))) (.app (.var 0) (.lit .unit)))⟩

theorem compound_occurrence_not_treated_as_direct :
    covariantDisplay (Program.ground (n := 1) passedCompound) = none := rfl

theorem covariance_never_reopens_bad_monomorphic_draft :
    covariantDisplay (Program.ground (n := 1) Monomorphic.bad) = none := rfl

theorem covariance_never_skips_malformed_unused_draft :
    covariantDisplay (Program.ground (n := 1) discardedBad) = none := rfl

end Yulang.I146.C699.Local.Seed.Covariant
