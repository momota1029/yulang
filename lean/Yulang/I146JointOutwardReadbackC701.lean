import Yulang.I146JointLexicalWalkC701

/-! The two policies compose without any authored shape test:
the ordinary local close leaves the earlier outward demand intact,
and the root application now retains the nested row-positive value. -/
namespace Yulang.I146.C701.Joint

open Core.PresenceGeneration (Comp TyTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Draft Call)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I146.C699.Local.ScalarLambda (binder)
open Yulang.I146.C699.Local.GroundScope (valCode)
open Yulang.I146.C700.BoolLedger (root)
open Yulang.I146.C700.SelfDemand (sealedRoot)
open Yulang.I146.C701.TreeModel (callCode site)
open Yulang.I146.C701.Covariant (clipped)
open Yulang.I146.C701.Covariant.Data (same_model_if_equal_evaluation)
open Yulang.I146.C701.Signed (permittedValue)
open Yulang.I146.C701.Signed.Higher
  (signed_seal_exactly_matches_clamp capturedCalls moving moving_evaluates)
open Yulang.I146.C701.Boundary (outwardCapture pending rawInput reifiedInput innerFunction outward_capture_has_a_clipped_model)
open Yulang.I145.C697.Arrow (fnValue evalRows)
open Common (rowEmpty)

def nestedArgument : Code n :=
  let formal := site (n := n) 0
  let result := site (n := n) 1
  .pure (.arrow formal.ty formal.row result.ty (.join (.var binder) result.row))

def actualCalls : List (Call n) := [⟨site 0,1⟩,⟨nestedArgument,2⟩]

def emitted : Draft n := ⟨[],sealedRoot actualCalls (callCode 2)⟩

theorem actual_joint_walker_keeps_both_outward_calls :
    draft (n := n) outwardCapture = some emitted := rfl

theorem all_actual_arguments_in_the_joint_closure :
    ∀ q ∈ (actualCalls : List (Call n)), permittedValue true q.input.ty = true := by
  intro q held
  rcases List.mem_cons.mp held with rfl | rest
  · rfl
  · obtain rfl := List.mem_singleton.mp rest
    rfl

theorem actual_joint_scheme_evaluation (s : Nat) (ρ : Port n → Computation) :
    valCode s ρ emitted.code =
      let d := clipped (pending (ρ (.site 0)) (ρ (.site 1)) (ρ (.site 2))) (ρ .argument)
      fnValue d (evalRows d.2 (ρ (.site 2))) rowEmpty := by
  change valCode s ρ (sealedRoot actualCalls (callCode 2)) = _
  rw [signed_seal_exactly_matches_clamp s ρ _ _ all_actual_arguments_in_the_joint_closure]
  have A : moving s ρ (site 0) = rawInput (ρ (.site 0)) := by
    apply same_model_if_equal_evaluation
    intro x
    rw [moving_evaluates s ρ (site 0) (by rfl)]
    rfl
  have B : moving s ρ nestedArgument = reifiedInput (ρ (.site 0)) (ρ (.site 1)) := by
    apply same_model_if_equal_evaluation
    intro x
    rw [moving_evaluates s ρ nestedArgument (by rfl)]
    rfl
  have uses : capturedCalls s ρ actualCalls = pending (ρ (.site 0)) (ρ (.site 1)) (ρ (.site 2)) := by
    change [(moving s ρ (site 0),ρ (.site 1)),(moving s ρ nestedArgument,ρ (.site 2))] = _
    rw [A,B]
    rfl
  rw [uses]
  let d := clipped (pending (ρ (.site 0)) (ρ (.site 1)) (ρ (.site 2))) (ρ .argument)
  apply congrArg (fun result => fnValue d result rowEmpty)
  exact Yulang.I146.C701.TreeModel.code_tree_matches (.call .root) s ρ d 2

theorem verified_joint_outward_capture :
    ∃ r : Readback (Port 1), display outwardCapture = some r ∧
      ∀ out, Declarative outwardCapture out ↔ ∃ ρ, r.Up 1 ρ out := by
  obtain ⟨r,got⟩ : ∃ r : Readback (Port 1), checked [] emitted.code = some r := ⟨_,rfl⟩
  have read := (checked_contract _ _ _ got).2.2
  refine ⟨r,?_,fun out => (outward_capture_has_a_clipped_model out).trans ?_⟩
  · rw [display,actual_joint_walker_keeps_both_outward_calls]
    exact got
  · constructor
    · rintro ⟨dom,inner,result,raw,above⟩
      let ρ : Port 1 → Computation
        | .argument => raw
        | .site 0 => dom
        | .site 1 => inner
        | .site 2 => result
        | _ => (.bottom,rowEmpty)
      refine ⟨ρ,(read 1 ρ out).mpr ?_⟩
      change Comp.le Common.model (valCode 1 ρ emitted.code) out
      rw [actual_joint_scheme_evaluation]
      exact above
    · rintro ⟨ρ,exactly⟩
      have known : Comp.le Common.model (valCode 1 ρ emitted.code) out := (read 1 ρ out).mp exactly
      rw [actual_joint_scheme_evaluation] at known
      exact ⟨ρ (.site 0),ρ (.site 1),ρ (.site 2),ρ .argument,known⟩

end Yulang.I146.C701.Joint
