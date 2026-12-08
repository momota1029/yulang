import Yulang.I146ComputedGuardModelC701

/-! A printable and exact guard plan, not yet obtained from the
constructor-level traversal. One result slot is narrowed as a value;
its original effect row remains shared and is not forced to be empty. -/
namespace Yulang.I146.C701.Joint.Computed

open Core.PresenceGeneration (Comp CompTerm TyTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Draft Call)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I146.C699.Local.ScalarLambda (binder)
open Yulang.I146.C699.Local.GroundScope (valCode)
open Yulang.I146.C699.Local (plug)
open Yulang.I146.C700.BoolLedger (root)
open Yulang.I146.C700.SelfDemand (sealedRoot)
open Yulang.I146.C701.TreeModel (site callCode)
open Yulang.I146.C701.Covariant (clipped)
open Yulang.I146.C701.Covariant.Data (same_model_if_equal_evaluation)
open Yulang.I146.C701.Signed (permittedValue)
open Yulang.I146.C701.Signed.Higher (signed_seal_exactly_matches_clamp capturedCalls moving moving_evaluates)
open Yulang.I145.C697.Arrow (fnValue evalRows)
open Common (rowEmpty)

def argumentAfterGuard : Code n :=
  ⟨.var binder,.join (.var binder) (site 0).row⟩

def guardCalls : List (Call n) := [⟨.pure (.base .unit),0⟩,⟨argumentAfterGuard,1⟩]
def unsealedGuard : Code n := sealedRoot guardCalls (callCode 1)

def substituteBoolean (slot : Name (Port n)) : Code n :=
  if slot = .param (.site 0) then ⟨.inter (.var slot) (.base .bool),.var slot⟩
  else .var slot

def plannedGuard : Code n := unsealedGuard.subst substituteBoolean

theorem boolean_substitution_honors_value_and_row (s : Nat) (ρ : Port n → Computation) :
    (fun key => (substituteBoolean key).eval Common.model (decode s ρ)) =
      decode s (plug ρ 0 (booleanClamp (ρ (.site 0)))) := by
  funext key
  by_cases h : key = .param (.site 0)
  · subst key
    simp only [substituteBoolean,ite_true]
    change booleanClamp (ρ (.site 0)) = plug ρ 0 (booleanClamp (ρ (.site 0))) (.site 0)
    rw [Yulang.I146.C699.Local.plug_at]
  · simp only [substituteBoolean,h,ite_false]
    rw [Yulang.I146.C699.Local.plug_name_else _ _ _ _ _ h]
    rfl

theorem guard_raw_plan_matches_demands (s : Nat) (ρ : Port n → Computation) :
    valCode s ρ unsealedGuard =
      let d := clipped (demands (ρ (.site 0)) (ρ (.site 1))) (ρ .argument)
      fnValue d (evalRows d.2 (ρ (.site 1))) rowEmpty := by
  have acceptable : ∀ q ∈ (guardCalls : List (Call n)), permittedValue true q.input.ty = true := by
    intro q m
    rcases List.mem_cons.mp m with rfl | rest
    · rfl
    · obtain rfl := List.mem_singleton.mp rest
      rfl
  change valCode s ρ (sealedRoot guardCalls (callCode 1)) = _
  rw [signed_seal_exactly_matches_clamp s ρ _ _ acceptable]
  have A : moving s ρ (.pure (.base .unit)) = ⟨fun _ => unitInput,fun _ => Yulang.I143.C679.LetEta.comp_refl _⟩ := by
    apply same_model_if_equal_evaluation
    intro x
    rw [moving_evaluates s ρ _ (by rfl)]
    rfl
  have B : moving s ρ argumentAfterGuard = guardArg (ρ (.site 0)) := by
    apply same_model_if_equal_evaluation
    intro x
    rw [moving_evaluates s ρ _ (by rfl)]
    rfl
  have calls : capturedCalls s ρ guardCalls = demands (ρ (.site 0)) (ρ (.site 1)) := by
    change [(moving s ρ (.pure (.base .unit)),ρ (.site 0)),
      (moving s ρ argumentAfterGuard,ρ (.site 1))] = _
    rw [A,B]
    rfl
  rw [calls]
  let d := clipped (demands (ρ (.site 0)) (ρ (.site 1))) (ρ .argument)
  apply congrArg (fun r => fnValue d r rowEmpty)
  exact Yulang.I146.C701.TreeModel.code_tree_matches (.call .root) s ρ d 1

theorem guard_plan_matches_only_a_boolean_result (s : Nat) (ρ : Port n → Computation) :
    valCode s ρ plannedGuard =
      let d := clipped (demands (booleanClamp (ρ (.site 0))) (ρ (.site 1))) (ρ .argument)
      fnValue d (evalRows d.2 (ρ (.site 1))) rowEmpty := by
  let bound := plug ρ 0 (booleanClamp (ρ (.site 0)))
  change (unsealedGuard.subst substituteBoolean).eval Common.model (decode s ρ) = _
  rw [CompTerm.eval_subst,boolean_substitution_honors_value_and_row]
  change valCode s bound unsealedGuard = _
  rw [guard_raw_plan_matches_demands]
  have g : bound (.site 0) = booleanClamp (ρ (.site 0)) := Yulang.I146.C699.Local.plug_at _ _ _
  have r : bound (.site 1) = ρ (.site 1) := rfl
  have x : bound .argument = ρ .argument := rfl
  rw [g,r,x]

theorem guard_plan_checked_is_exact_but_not_emitted :
    ∃ r : Readback (Port 1), checked [] plannedGuard = some r ∧
      (∀ out, Declarative computedGuard out ↔ ∃ ρ, r.Up 1 ρ out) ∧
      Yulang.I146.C701.Joint.display (n := 1) computedGuard = none := by
  obtain ⟨r,got⟩ : ∃ r : Readback (Port 1), checked [] plannedGuard = some r := ⟨_,rfl⟩
  have pass := (checked_contract _ _ _ got).2.2
  refine ⟨r,got,fun out => (computed_guard_exact_declarative_model out).trans ?_,rfl⟩
  constructor
  · rintro ⟨g,v,raw,h⟩
    let ρ : Port 1 → Computation
      | .argument => raw
      | .site 0 => g
      | .site 1 => v
      | _ => (.bottom,rowEmpty)
    refine ⟨ρ,(pass 1 ρ out).mpr ?_⟩
    change Comp.le Common.model (valCode 1 ρ plannedGuard) out
    rw [guard_plan_matches_only_a_boolean_result]
    exact h
  · rintro ⟨ρ,h⟩
    have p : Comp.le Common.model (valCode 1 ρ plannedGuard) out := (pass 1 ρ out).mp h
    rw [guard_plan_matches_only_a_boolean_result] at p
    exact ⟨ρ (.site 0),ρ (.site 1),ρ .argument,p⟩

end Yulang.I146.C701.Joint.Computed
