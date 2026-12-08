import Yulang.I146HigherSelfSourceC701

/-! Use the same lexical call step and root closure under a full
two-polarity argument proof. The computed root alone is clipped;
site identities are unchanged. -/
namespace Yulang.I146.C701.Signed.Higher

open Yulang.I146.C701.Covariant (ArgModel Demands written clipped)
open Yulang.I146.C701.Signed (argumentModel permittedValue signedTest)
open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Build Draft Call)
open Yulang.I146.C698.Shared.Assembly.Ground (Code joined)
open Yulang.I146.C699.Local (localArrow finMeet callPair demand_eval)
open Yulang.I146.C699.Local.GroundScope (valCode)
open Yulang.I146.C699.Local.Higher (State Val allocate addCall)
open Yulang.I146.C699.Local.ScalarLambda (binder)
open Yulang.I146.C699.Local.Seed.Transport (CapturedInput clamp)
open Yulang.I146.C700.BoolLedger (root root_reset decode_root_else)
open Yulang.I146.C700.SelfDemand (rootCode substituteRoot sealedRoot)
open Yulang.I146.C701.Walk (walk)
open Yulang.I145.C697.Arrow (fnValue)
open Common (rowEmpty)

def moving (s : Nat) (ρ : Port n → Computation) (c : Code n) : ArgModel :=
  if supported : permittedValue true c.ty = true then argumentModel s ρ c supported
  else ArgModel.embed (.fixed (valCode s ρ c))

def capturedCalls (s : Nat) (ρ : Port n → Computation) (ls : List (Call n)) : Demands :=
  ls.map fun c => (moving s ρ c.input,ρ (.site c.site))

theorem moving_evaluates (s : Nat) (ρ : Port n → Computation) (c : Code n)
    (h : permittedValue true c.ty = true) (x : Computation) :
    (moving s ρ c).eval x = valCode s (root ρ x) c := by
  unfold moving
  rw [dite_eq_left h]
  rfl

theorem signed_demands_are_read_exactly (s : Nat) (ρ : Port n → Computation) (q : List (Call n))
    (bounded : ∀ m ∈ q, permittedValue true m.input.ty = true) (x : Computation) :
    written (capturedCalls s ρ q) x = q.map (callPair s (root ρ x)) := by
  unfold capturedCalls written
  rw [List.map_map]
  apply List.map_congr_left
  intro d found
  change ((moving s ρ d.input).eval x,ρ (.site d.site)) = callPair s (root ρ x) d
  rw [moving_evaluates s ρ d.input (bounded d found) x]
  rfl

theorem signed_seal_exactly_matches_clamp (s : Nat) (ρ : Port n → Computation) (calls : List (Call n))
    (body : Code n) (h : ∀ q ∈ calls, permittedValue true q.input.ty = true) :
    valCode s ρ (sealedRoot calls body) =
      let d := clipped (capturedCalls s ρ calls) (ρ .argument)
      fnValue d (valCode s (root ρ d) body) rowEmpty := by
  let d := clipped (capturedCalls s ρ calls) (ρ .argument)
  have fit : valCode s ρ (rootCode calls) = d := by
    change ((.inter (ρ .argument).1 ((finMeet calls).eval Common.model (decode s ρ)) : Common.Ty),(ρ .argument).2) = _
    unfold d clipped
    rw [signed_demands_are_read_exactly s ρ calls h,root_reset,demand_eval]
    rfl
  have point (key : Name (Port n)) : valCode s ρ (substituteRoot calls key) = decode s (root ρ d) key := by
    by_cases eq : key = binder
    · subst key
      change valCode s ρ (if (binder : Name (Port n)) = binder then rootCode calls else .var binder) = d
      rw [ite_eq_left rfl]
      exact fit
    · simp only [substituteRoot,eq,ite_false]
      rw [decode_root_else _ _ _ _ eq]
      rfl
  change fnValue (valCode s ρ (rootCode calls))
    ((body.subst (substituteRoot calls)).eval Common.model (decode s ρ)) rowEmpty =
    fnValue d (valCode s (root ρ d) body) rowEmpty
  rw [fit,CompTerm.eval_subst]
  congr 2
  funext key
  exact point key

def signedCall (f x : Code n) (st : State n) : Option (Code n × State n) :=
  match f.ty with
  | .var (.param .argument) =>
    if permittedValue true x.ty then
      let (out,next) := allocate st
      some (⟨out.ty,joined f.row out.row⟩,{next with internal :=
        {next.internal with calls := next.internal.calls ++ [⟨x,st.internal.next⟩]}})
    else none
  | _ => addCall f x st

def signedDraft (i : Input s) : Option (Draft n) := do
  let (code,st) ← walk localArrow signedCall i
  if !st.calls.isEmpty && st.calls.all (fun c => permittedValue true c.input.ty) then
    return ⟨[],sealedRoot st.calls code⟩
  else none

def signedReadback (i : Input s) : Option (Readback (Port n)) := do
  let result ← signedDraft i
  checked result.allowed result.code

end Yulang.I146.C701.Signed.Higher
