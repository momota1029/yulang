import Yulang.I146HigherPayloadCallStepsC701

/-! The same constructed three sites work for every recursive lexical
payload, with exact readback of the result effects and value types. -/
namespace Yulang.I146.C701.Signed.Higher

open Core.PresenceGeneration (Comp CompTerm TyTerm RowTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Declarative)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Draft Call)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I146.C698.Shared.Assembly.Higher (termSize)
open Yulang.I146.C699.Local (localArrow localKey)
open Yulang.I146.C699.Local.Higher (State Val)
open Yulang.I146.C699.Local.ScalarLambda (binder)
open Yulang.I146.C699.Local.GroundScope (valCode)
open Yulang.I146.C700.BoolLedger (root)
open Yulang.I146.C700.SelfDemand (sealedRoot)
open Yulang.I146.C700.ReadbackTotal
open Yulang.I146.C701.TreeModel (tree_surface site callCode seal_surface_of)
open Yulang.I146.C701.Walk (scan materialize walk)
open Yulang.I146.C701.Covariant (clipped)
open Yulang.I146.C701.Covariant.Data (Shape model model_matches_argument_code
  argument_is_existing same_model_if_equal_evaluation)
open Yulang.I146.C701.Signed (permittedValue)
open Yulang.I145.C697.Arrow (fnValue evalRows)
open Yulang.I145.C697.Surface (Existing)
open Common (rowEmpty)

def payloadDraft (a : Shape) : Draft n := ⟨[],sealedRoot [⟨emittedInner a,2⟩] (callCode 2)⟩

theorem actual_payload_draft (a : Shape) :
    signedDraft (payloadInput (s := s) a) = some (payloadDraft (n := n) a) := by
  let body := payloadBody (s := s) a
  let budget := termSize body * 4 + 1
  have cost : a.depth ≤ termSize (payloadAt (s := s) 1 a) := payload_cost a 1
  have room : a.depth ≤ budget := by unfold budget body payloadBody; simp only [termSize]; omega
  have ran := actual_outer_walk (s := s) (n := n) a budget room
  unfold signedDraft walk
  change (do
    let (out,st) ← (do
      let (v,st) ← scan (s := s) (n := n) [] localArrow signedCall (budget+3)
        [.code (.var binder)] body previewStart
      let (c,done) ← materialize [] localArrow signedCall (budget+3) v st
      if done.pending.isEmpty && done.localDemands.isEmpty && done.active.isEmpty then
        some (c,done.internal) else none)
    if !st.calls.isEmpty && st.calls.all (fun c => permittedValue true c.input.ty) then
      return (⟨[],sealedRoot st.calls out⟩ : Draft n) else none) = _
  rw [ran]
  simp only [bind,Option.bind_some,reify_code_succeeds_immediately]
  change (if !([⟨emittedInner a,2⟩] : List (Call n)).isEmpty &&
    ([⟨emittedInner a,2⟩] : List (Call n)).all (fun c => permittedValue true c.input.ty) then
    some (payloadDraft a) else none) = _
  simp only [List.isEmpty_cons,List.all_cons,signed_supports_emitted_inner,List.all_nil,
    Bool.not_false,Bool.and_self,ite_true]

theorem reified_payload_argument_eval (s : Nat) (a : Shape) (ρ : Port n → Computation) (x : Computation) :
    valCode s (root ρ x) (emittedInner a) =
      returnedClosure ((model a).eval x) (ρ (.site 1)) (ρ (.site 0)).2 := by
  change returnedClosure (valCode s (root ρ x) a.code) (ρ (.site 1)) (ρ (.site 0)).2 = _
  rw [model_matches_argument_code]

theorem named_payload_scheme_eval (s : Nat) (a : Shape) (ρ : Port n → Computation) :
    valCode s ρ (payloadDraft a).code =
      let d := clipped (higherDemands (model a) (ρ (.site 1)) (ρ (.site 0)).2 (ρ (.site 2))) (ρ .argument)
      fnValue d (evalRows d.2 (ρ (.site 2))) rowEmpty := by
  have approved :
      ∀ q ∈ ([⟨emittedInner a,2⟩] : List (Call n)), permittedValue true q.input.ty = true :=
    fun _ hit => (List.mem_singleton.mp hit).symm ▸ signed_supports_emitted_inner a
  change valCode s ρ (sealedRoot [⟨emittedInner a,2⟩] (callCode 2)) = _
  rw [signed_seal_exactly_matches_clamp s ρ _ _ approved]
  have same : moving s ρ (emittedInner a) = innerArg (model a) (ρ (.site 1)) (ρ (.site 0)).2 :=
    same_model_if_equal_evaluation (fun x =>
      (moving_evaluates s ρ (emittedInner a) (signed_supports_emitted_inner a) x).trans
        (reified_payload_argument_eval s a ρ x))
  have uses : capturedCalls s ρ [⟨emittedInner a,2⟩] =
      higherDemands (model a) (ρ (.site 1)) (ρ (.site 0)).2 (ρ (.site 2)) := by
    change [(moving s ρ (emittedInner a),ρ (.site 2))] = _
    rw [same]
    rfl
  rw [uses]
  let d := clipped (higherDemands (model a) (ρ (.site 1)) (ρ (.site 0)).2 (ρ (.site 2))) (ρ .argument)
  apply congrArg (fun result => fnValue d result rowEmpty)
  exact Yulang.I146.C701.TreeModel.code_tree_matches (.call .root) s ρ d 2

theorem reified_argument_uses_existing_type (a : Shape) :
    Existing (emittedInner (n := n) a).ty ∧ CodeClear (emittedInner (n := n) a) := by
  have aSyntax := argument_is_existing (n := n) a
  have g : CodeClear (site (n := n) 0) := clear_code_variable (fun _ no => by cases no)
  have b : CodeClear (site (n := n) 1) := clear_code_variable (fun _ no => by cases no)
  have V := clear_append (clear_append (clear_append aSyntax.2.1 aSyntax.2.2) b.1) b.2
  have dom := clear_append V (clear_nil (α := Port n))
  have resultRows := clear_append g.2 b.2
  exact ⟨.arrow _ _ (.inter (.arrow _ _ aSyntax.1 (.var _)) .top) (.var _),
    clear_pure (clear_append (clear_append (clear_append dom g.2) b.1) resultRows)⟩

theorem payload_checked_total (a : Shape) :
    ∃ r : Readback (Port n), checked [] (payloadDraft a).code = some r := by
  have good := seal_surface_of ([⟨emittedInner a,2⟩] : List (Call n)) (callCode 2)
    (tree_surface (Yulang.I146.C701.TreeModel.Tree.call .root) 2)
    (fun q m => (List.mem_singleton.mp m).symm ▸ reified_argument_uses_existing_type a)
  exact checked_total_given_surface [] _ good.1
    (fun _ mem => False.elim (clear_code_names _ good.2 _ mem))

theorem all_higher_payloads_are_actually_checked (a : Shape) :
    ∃ r : Readback (Port n), signedReadback (payloadInput (s := s) a) = some r ∧
      ∀ out, Declarative (payloadInput (s := s) a) out ↔ ∃ ρ, r.Up s ρ out := by
  obtain ⟨r,got⟩ := payload_checked_total (n := n) a
  have read := (checked_contract _ _ _ got).2.2
  refine ⟨r,?_,fun out => (independent_payload_source_models a out).trans ?_⟩
  · rw [signedReadback,actual_payload_draft]
    exact got
  · constructor
    · rintro ⟨inner,localRows,result,raw,above⟩
      let ρ : Port n → Computation
        | .argument => raw
        | .site 0 => (.bottom,localRows)
        | .site 1 => inner
        | .site 2 => result
        | _ => (.bottom,rowEmpty)
      refine ⟨ρ,(read s ρ out).mpr ?_⟩
      change Comp.le Common.model (valCode s ρ (payloadDraft a).code) out
      rw [named_payload_scheme_eval]
      exact above
    · rintro ⟨ρ,exactly⟩
      have known : Comp.le Common.model (valCode s ρ (payloadDraft a).code) out := (read s ρ out).mp exactly
      rw [named_payload_scheme_eval] at known
      exact ⟨ρ (.site 1),(ρ (.site 0)).2,ρ (.site 2),ρ .argument,known⟩

end Yulang.I146.C701.Signed.Higher
