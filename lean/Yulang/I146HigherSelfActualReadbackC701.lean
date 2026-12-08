import Yulang.I146SignedRootTrialC701

/-! Recover a previously typable but deferred higher-order root call
by following ordinary syntax and the double variance crossing.
No expected type, demand, or model is supplied to the walker. -/
namespace Yulang.I146.C701.Signed.Higher

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Draft Call)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I146.C699.Local.GroundScope (valCode)
open Yulang.I146.C699.Local.ScalarLambda (binder)
open Yulang.I146.C700.BoolLedger (root)
open Yulang.I146.C700.SelfDemand (sealedRoot)
open Yulang.I146.C701.TreeModel (callCode)
open Yulang.I146.C701.Covariant (negativeCapture clipped Data.same_model_if_equal_evaluation)
open Yulang.I146.C701.Signed (permittedValue)
open Yulang.I145.C697.Arrow (fnValue evalRows)
open Common (rowEmpty)

def retainedInner : Code n :=
  let j : Name (Port n) := .param (.site 0)
  let result : Name (Port n) := .param (.site 1)
  let answered := Core.PresenceGeneration.TyTerm.arrow (.var binder) (.var binder) (.var result) (.var result)
  .pure (.arrow (.inter answered .top) (.var j) (.var result) (.join (.var j) (.var result)))

def actualHigher : Draft n := ⟨[],sealedRoot [⟨retainedInner,2⟩] (callCode 2)⟩

theorem actual_higher_root_call_is_generated :
    signedDraft (n := n) negativeCapture = some actualHigher := rfl

theorem actual_function_argument_requires_double_crossing :
    Yulang.I146.C701.Covariant.covariantType (retainedInner (n := n)).ty = false ∧
      permittedValue true (retainedInner (n := n)).ty = true := ⟨rfl,rfl⟩

theorem captured_function_is_read_correctly (s : Nat) (ρ : Port n → Computation) (x : Computation) :
    valCode s (root ρ x) retainedInner = returnedClosure x (ρ (.site 1)) (ρ (.site 0)).2 := rfl

theorem actual_higher_scheme_represents_exact_models (s : Nat) (ρ : Port n → Computation) :
    valCode s ρ actualHigher.code =
      let d := clipped (demands (ρ (.site 1)) (ρ (.site 0)).2 (ρ (.site 2))) (ρ .argument)
      fnValue d (evalRows d.2 (ρ (.site 2))) rowEmpty := by
  have approved : ∀ q ∈ ([⟨retainedInner,2⟩] : List (Call n)), permittedValue true q.input.ty = true :=
    fun q seen => (List.mem_singleton.mp seen).symm ▸ actual_function_argument_requires_double_crossing.2
  change valCode s ρ (sealedRoot [⟨retainedInner,2⟩] (callCode 2)) = _
  rw [signed_seal_exactly_matches_clamp s ρ _ _ approved]
  have same : moving s ρ retainedInner = higherArg (ρ (.site 1)) (ρ (.site 0)).2 :=
    Yulang.I146.C701.Covariant.Data.same_model_if_equal_evaluation (fun x =>
      (moving_evaluates s ρ retainedInner actual_function_argument_requires_double_crossing.2 x).trans
        (captured_function_is_read_correctly s ρ x))
  have uses : capturedCalls s ρ [⟨retainedInner,2⟩] = demands (ρ (.site 1)) (ρ (.site 0)).2 (ρ (.site 2)) := by
    change [(moving s ρ retainedInner,ρ (.site 2))] = _
    rw [same]
    rfl
  rw [uses]
  let d := clipped (demands (ρ (.site 1)) (ρ (.site 0)).2 (ρ (.site 2))) (ρ .argument)
  apply congrArg (fun result => fnValue d result rowEmpty)
  exact Yulang.I146.C701.TreeModel.code_tree_matches (.call .root) s ρ d 2

theorem actual_checked_higher_self_all_results :
    ∃ r : Readback (Port 1), signedReadback negativeCapture = some r ∧
      ∀ out, Declarative negativeCapture out ↔ ∃ ρ, r.Up 1 ρ out := by
  obtain ⟨r,got⟩ : ∃ r : Readback (Port 1), checked [] actualHigher.code = some r := ⟨_,rfl⟩
  have read := (checked_contract _ _ _ got).2.2
  refine ⟨r,?_,fun out => (exact_double_crossing_source out).trans ?_⟩
  · rw [signedReadback,actual_higher_root_call_is_generated]
    exact got
  · constructor
    · rintro ⟨inner,localRows,result,raw,above⟩
      let ρ : Port 1 → Computation
        | .argument => raw
        | .site 0 => (.bottom,localRows)
        | .site 1 => inner
        | .site 2 => result
        | _ => (.bottom,rowEmpty)
      refine ⟨ρ,(read 1 ρ out).mpr ?_⟩
      change Comp.le Common.model (valCode 1 ρ actualHigher.code) out
      rw [actual_higher_scheme_represents_exact_models]
      exact above
    · rintro ⟨ρ,exactly⟩
      have known : Comp.le Common.model (valCode 1 ρ actualHigher.code) out := (read 1 ρ out).mp exactly
      rw [actual_higher_scheme_represents_exact_models] at known
      exact ⟨ρ (.site 1),(ρ (.site 0)).2,ρ (.site 2),ρ .argument,known⟩

end Yulang.I146.C701.Signed.Higher
