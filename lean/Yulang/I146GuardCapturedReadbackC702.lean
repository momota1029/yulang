import Yulang.I146GuardCapturedModelC702
import Yulang.I146CompoundGuardReadbackC702

/-! Automatic readback for the real captured guard. Parameters for the
local formal, captured condition-call result, and exterior result stay
separate. Only the middle port is a Boolean value obligation. -/
namespace Yulang.I146.C702.Guard.Mixed

open Inference (Base)
open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Call Draft)
open Yulang.I146.C698.Shared.Assembly.Ground (Code joined)
open Yulang.I146.C699.Local.ScalarLambda (binder)
open Yulang.I146.C699.Local.GroundScope (valCode ground_row_join)
open Yulang.I146.C700.BoolLedger (root)
open Yulang.I146.C700.SelfDemand (sealedRoot)
open Yulang.I146.C701.TreeModel (site callCode arg_surface site_surface seal_surface_of)
open Yulang.I146.C701.Covariant (clipped)
open Yulang.I146.C701.Covariant.Data (same_model_if_equal_evaluation)
open Yulang.I146.C701.Signed.Higher (moving moving_evaluates capturedCalls signed_seal_exactly_matches_clamp)
open Yulang.I146.C702.Guard.Chain (guardModel)
open Yulang.I145.C697.Arrow (fnValue evalRows)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I146.C700.ReadbackTotal
open Yulang.I146.C702.Guard.Compound (substitution_keeps_printable_and_visible_syntax)
open Common (rowEmpty)

def argumentCode : Code n :=
  .pure (.arrow (site 0).ty (site 0).row (site 0).ty
    (joined (callCode (n := n) 1).row (site 0).row))

def generatedCalls (tag : Base) : List (Call n) :=
  [⟨.pure (.base tag),1⟩, ⟨argumentCode,2⟩]

def readbackCode (tag : Base) : Code n :=
  (sealedRoot (generatedCalls tag) (callCode 2)).subst (substitution [1])

set_option maxHeartbeats 2500000 in
theorem checked_shape_comes_from_both_real_lexical_sources (tag : Base) :
    draft (n := n) (direct tag) = some ⟨[],readbackCode tag⟩ ∧
      draft (n := n) (captured tag) = some ⟨[],readbackCode tag⟩ :=
  ⟨rfl,rfl⟩

theorem actual_argument_is_the_captured_arrow (s : Nat) (ρ : Port n → Computation)
    (x : Computation) :
    valCode s (root ρ x) argumentCode = localArrow (ρ (.site 0)) (ρ (.site 1)) x := by
  unfold argumentCode valCode localArrow guardedFormal
  have finalRow :
      (joined (callCode (n := n) 1).row (site 0).row).eval Common.model (decode s (root ρ x)) =
        Common.rowJoin (Common.rowJoin x.2 (ρ (.site 1)).2) (ρ (.site 0)).2 := by
    rw [ground_row_join]
    change Common.rowJoin ((joined (.var binder) (site (n := n) 1).row).eval
      Common.model (decode s (root ρ x))) (ρ (.site 0)).2 = _
    rw [ground_row_join]
    rfl
  change fnValue (ρ (.site 0)) ((ρ (.site 0)).1,
       (joined (callCode (n := n) 1).row (site 0).row).eval Common.model (decode s (root ρ x))) rowEmpty = _
  rw [finalRow]

theorem all_captured_arrows_have_the_declared_model (tag : Base) (s : Nat) (ρ : Port n → Computation) :
    valCode s ρ (readbackCode tag) =
      let v := ρ (.site 2)
      let use := demands tag (ρ (.site 0)) (ρ (.site 1)) v
      let d := clipped use (ρ .argument)
      fnValue d (evalRows d.2 v) rowEmpty := by
  have supported : ∀ q ∈ (generatedCalls tag : List (Call n)),
      Yulang.I146.C701.Signed.permittedValue true q.input.ty = true := by
    intro q hit
    rcases List.mem_cons.mp hit with rfl|z
    · rfl
    · obtain rfl := List.mem_singleton.mp z
      rfl
  unfold readbackCode valCode
  rw [simultaneous_narrowing_interprets_any_code]
  let ν := narrow [1] ρ
  change valCode s ν (sealedRoot (generatedCalls tag) (callCode 2)) = _
  rw [signed_seal_exactly_matches_clamp _ _ _ _ supported]
  have lit : moving s ν (.pure (.base tag)) = guardModel tag := by
    apply same_model_if_equal_evaluation
    intro x
    rw [moving_evaluates s _ _ rfl]
    rfl
  have ar : moving s ν argumentCode = captureArgument (ρ (.site 0)) (ρ (.site 1)) := by
    apply same_model_if_equal_evaluation
    intro x
    rw [moving_evaluates s _ _ rfl,actual_argument_is_the_captured_arrow]
    have row := narrow_preserves_the_row [1] ρ (.site 1)
    change fnValue (ρ (.site 0)) ((ρ (.site 0)).1,
      Common.rowJoin (Common.rowJoin x.2 (ν (.site 1)).2) (ρ (.site 0)).2) rowEmpty = _
    rw [row]
    rfl
  have found : capturedCalls s ν (generatedCalls tag) =
      demands tag (ρ (.site 0)) (ρ (.site 1)) (ρ (.site 2)) := by
    change [(moving s ν (.pure (.base tag)),ν (.site 1)),(moving s ν argumentCode,ν (.site 2))] = _
    rw [lit,ar]
    rfl
  rw [found]
  let d := clipped (demands tag (ρ (.site 0)) (ρ (.site 1)) (ρ (.site 2))) (ρ .argument)
  change fnValue d (valCode s (root ν d) (callCode 2)) rowEmpty = _
  apply congrArg (fun q => fnValue d q rowEmpty)
  change ((ρ (.site 2)).1,(joined (.var binder) (site (n := n) 2).row).eval Common.model
    (decode s (root ν d))) = _
  rw [ground_row_join]
  rfl

def chosen (localResult g v raw : Computation) : Port n → Computation
  | .argument => raw
  | .site 0 => localResult
  | .site 1 => g
  | .site 2 => v
  | _ => (.bottom,rowEmpty)

theorem captured_arrow_passes_the_public_checker (tag : Base) :
    ∃ r : Readback (Port n), checked [] (readbackCode tag) = some r := by
  have A := site_surface (n := n) 0
  have B := site_surface (n := n) 1
  have R := arg_surface (n := n) .root
  have C := site_surface (n := n) 2
  have ar : Existing (argumentCode (n := n)).ty ∧ CodeClear (argumentCode (n := n)) :=
    ⟨.arrow _ _ A.1 A.1,clear_pure (clear_append (clear_append (clear_append
      A.2.1 A.2.2) A.2.1) (clear_joined (clear_joined R.2.2 B.2.2) A.2.2))⟩
  have guards (q : Call n) (mem : q ∈ generatedCalls tag) : Existing q.input.ty ∧ CodeClear q.input := by
    rcases List.mem_cons.mp mem with rfl | rest
    · exact arg_surface (.lit tag)
    · obtain rfl := List.mem_singleton.mp rest
      exact ar
  have out : Existing (callCode (n := n) 2).ty ∧ CodeClear (callCode (n := n) 2) :=
    ⟨C.1,⟨C.2.1,clear_joined R.2.2 C.2.2⟩⟩
  have H := seal_surface_of (generatedCalls tag) (callCode 2) out guards
  have valid := substitution_keeps_printable_and_visible_syntax [1] _ H.1 H.2
  exact checked_total_given_surface [] (readbackCode tag) valid.1
    (fun k mem => False.elim (clear_code_names _ valid.2 k mem))

set_option maxHeartbeats 1000000 in
theorem actual_direct_capture_returns_one_exact_scheme (tag : Base) :
    ∃ r : Readback (Port n), display (direct tag) = some r ∧
      (∀ out, Declarative (direct tag) out ↔ ∃ ρ, r.Up 1 ρ out) ∧
      display (captured tag) = some r := by
  obtain ⟨r,got⟩ := captured_arrow_passes_the_public_checker (n := n) tag
  have read := (checked_contract _ _ _ got).2.2
  have same := checked_shape_comes_from_both_real_lexical_sources (n := n) tag
  have pulled (i : Input 1) (h : draft (n := n) i = some ⟨[],readbackCode tag⟩) :
      display i = some r := by
    simpa only [display,h,bind,Option.bind_some] using got
  refine ⟨r,pulled _ same.1,?_,pulled _ same.2⟩
  intro out
  rw [closed_capture_models]
  constructor
  · rintro ⟨a,g,v,raw,model⟩
    let env : Port n → Computation := chosen a g v raw
    refine ⟨env,(read 1 env out).mpr ?_⟩
    change Comp.le Common.model (valCode 1 env (readbackCode tag)) out
    rw [all_captured_arrows_have_the_declared_model]
    exact model
  · rintro ⟨env,up⟩
    have yes : Comp.le Common.model (valCode 1 env (readbackCode tag)) out := (read 1 env out).mp up
    rw [all_captured_arrows_have_the_declared_model] at yes
    exact ⟨env (.site 0),env (.site 1),env (.site 2),env .argument,yes⟩

end Yulang.I146.C702.Guard.Mixed
