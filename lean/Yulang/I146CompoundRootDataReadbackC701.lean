import Yulang.I146CompoundRootDataEmitterC701
import Yulang.I146ActualSelfReadbackC701

/-! A whole, explicitly delimited source fragment is now proven exact
for the positive-argument trial. The frozen exterior and old residual
fallback still are not replaced. -/
namespace Yulang.I146.C701.Covariant.Data

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Call)
open Yulang.I146.C698.Shared.Assembly.Ground (Code data joined)
open Yulang.I146.C699.Local.GroundScope (valCode ground_row_join)
open Yulang.I146.C700.BoolLedger (root)
open Yulang.I146.C700.SelfDemand (sealedRoot)
open Yulang.I146.C701.TreeModel (tree_surface seal_surface_of callCode)
open Yulang.I146.C701.Covariant
open Yulang.I146.C700.ReadbackTotal
open Yulang.I145.C697.Surface (Existing)
open Yulang.I145.C697.Arrow (fnValue evalRows)
open Common (rowEmpty)

theorem same_model_if_equal_evaluation {a b : ArgModel} (point : ∀ x, a.eval x = b.eval x) : a = b := by
  cases a with
  | mk e good =>
    cases b with
    | mk f valid =>
      have eq := funext point
      change e = f at eq
      cases eq
      rfl

theorem moving_argument_reads_minimum (a : Shape) (s : Nat) (ρ : Port n → Computation) :
    moving s ρ a.code = model a :=
  same_model_if_equal_evaluation (fun x =>
    (moving_evaluates s ρ a.code (positive_argument_code a) x).trans (model_matches_argument_code a s ρ x))

theorem argument_is_existing (a : Shape) :
    Existing (a.code (n := n)).ty ∧ CodeClear (a.code (n := n)) := by
  induction a with
  | root => exact Yulang.I146.C701.TreeModel.arg_surface .root
  | literal b => exact Yulang.I146.C701.TreeModel.arg_surface (.lit b)
  | pair l r il ir =>
    exact ⟨.pair il.1 ir.1,⟨clear_append il.2.1 ir.2.1,clear_joined il.2.2 ir.2.2⟩⟩
  | variant k a ih => exact ⟨.variant k ih.1,ih.2⟩

theorem checked_argument_total (a : Shape) :
    ∃ r : Readback (Port n), checked [] (pairResult a).code = some r := by
  let call : Call n := ⟨a.code,0⟩
  have good := seal_surface_of [call] (callCode 0)
    (tree_surface (Yulang.I146.C701.TreeModel.Tree.call .root) 0)
    (fun q mem => (List.mem_singleton.mp mem).symm ▸ argument_is_existing a)
  exact checked_total_given_surface [] _ good.1
    (fun key mem => False.elim (clear_code_names _ good.2 key mem))

theorem actual_readback_has_declared_models (a : Shape) (s : Nat) (ρ : Port n → Computation) :
    valCode s ρ (pairResult a).code =
      let d := clipped (demands a (ρ (.site 0))) (ρ .argument)
      fnValue d (evalRows d.2 (ρ (.site 0))) rowEmpty := by
  have use : ∀ q ∈ ([⟨a.code,0⟩] : List (Call n)), covariantType q.input.ty = true :=
    fun _ m => (List.mem_singleton.mp m).symm ▸ positive_argument_code a
  change valCode s ρ (sealedRoot [⟨a.code,0⟩] (callCode 0)) = _
  rw [positive_seal_exactly_matches_clamp s ρ _ _ use]
  have calls : capturedCalls s ρ [⟨a.code,0⟩] = demands a (ρ (.site 0)) := by
    change [(moving s ρ a.code,ρ (.site 0))] = _
    rw [moving_argument_reads_minimum]
    rfl
  rw [calls]
  let d := clipped (demands a (ρ (.site 0))) (ρ .argument)
  apply congrArg (fun b => fnValue d b rowEmpty)
  exact Yulang.I146.C701.TreeModel.code_tree_matches (.call .root) s ρ d 0

theorem positive_call_trial_checked_exact (a : Shape) :
    ∃ r : Readback (Port n), positiveReadback (a.input (s := s)) = some r ∧
      ∀ out, Declarative (a.input (s := s)) out ↔ ∃ ρ, r.Up s ρ out := by
  obtain ⟨r,h⟩ := checked_argument_total (n := n) a
  change checked (pairResult (n := n) a).allowed (pairResult a).code = some r at h
  have checkedMeaning := (checked_contract _ _ _ h).2.2
  refine ⟨r,?_,fun out => (profiled_source_results a out).trans ?_⟩
  · simpa only [positiveReadback,actual_compound_call_draft,bind,Option.bind_some] using h
  · constructor
    · rintro ⟨aResult,raw,up⟩
      let ρ : Port n → Computation
        | .argument => raw
        | .site 0 => aResult
        | _ => (.bottom,rowEmpty)
      refine ⟨ρ,(checkedMeaning s ρ out).mpr ?_⟩
      change Comp.le Common.model (valCode s ρ (pairResult a).code) out
      rw [actual_readback_has_declared_models]
      exact up
    · rintro ⟨ρ,shown⟩
      have sem : Comp.le Common.model (valCode s ρ (pairResult a).code) out :=
        (checkedMeaning s ρ out).mp shown
      rw [actual_readback_has_declared_models] at sem
      exact ⟨ρ (.site 0),ρ .argument,sem⟩

theorem old_compound_counterexample_is_actually_recovered :
    let source := Yulang.I146.C701.Walk.compoundRetained
    ∃ r : Readback (Port 1), positiveReadback source = some r ∧
      ∀ out, Declarative source out ↔ ∃ ρ, r.Up 1 ρ out :=
  positive_call_trial_checked_exact (.pair .root (.literal .bool))

end Yulang.I146.C701.Covariant.Data
