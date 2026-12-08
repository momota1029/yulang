import Yulang.I146BatchActualEntryC701

namespace Yulang.I146.C701.Eager

open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Draft base)
open Yulang.I146.C698.Shared.Assembly.Higher (termSize finish allowedValue)
open Yulang.I146.C699.Local.Higher (State Val)
open Yulang.I146.C699.Local (closeWithValue)
open Yulang.I146.C699.Local.Monomorphic.Run (evaluate reify draftWith)
open Yulang.I146.C700.Batch
open Yulang.I143.C687.CapturedBoth (runAST useAST)
open Yulang.I143.C689.CapturedBatch (tuple input index)

theorem draft_observes_full_finite_batch (b : Bool) (bs : List Bool) :
    draftWith closeWithValue (input (b::bs)) = some (materialized (b::bs)) := by
  let uses := b::bs
  let budget := termSize (.letE runAST (tuple uses)) * 4 + 4
  obtain ⟨extra,measured⟩ := fixed_budget_suffices uses
  have observed := full_finite_stream uses extra
  unfold draftWith
  change (do
    let (v,st) ← evaluate signatures closeWithValue budget parent (.letE runAST (tuple uses)) start
    let (c,done) ← reify signatures closeWithValue budget v st
    if done.pending.isEmpty && done.localDemands.isEmpty && done.active.isEmpty then
      finish c done.internal else none) = _
  have budgetEq : budget = extra + uses.length+15 := measured
  rw [budgetEq,observed]
  have evalCode : reify (s := 1) signatures closeWithValue (extra+uses.length+15)
      (.code (tupleCode uses 0)) (endState uses 0 0 [] true) =
      some (tupleCode uses 0,endState uses 0 0 [] true) := rfl
  simp only [bind,Option.bind_some,evalCode]
  rw [end_state_formula]
  have printed := no_unprinted_values uses 0
  have nonempty : (callStream uses 0).isEmpty = false := rfl
  have done : (uses.isEmpty && true) = false := rfl
  rw [done]
  change finish (tupleCode uses 0) ((before (0+2*uses.length) (0+2*uses.length)
    ([] ++ callStream uses 0) false).internal) = _
  simp only [before,finish,List.nil_append,printed,nonempty,Bool.not_false,Bool.and_self,ite_true,
    materialized,tuple_code_pure,rootName] <;> rfl

theorem actual_checked_finite_batch (b : Bool) (bs : List Bool) :
    ∃ r : Readback (Port 1),
      (do let d ← draftWith closeWithValue (input (b::bs))
          checked d.allowed d.code) = some r ∧
      ∀ out, Declarative (input (b::bs)) out ↔ ∃ ρ, r.Up 1 ρ out := by
  obtain ⟨r,h,all⟩ := materialized_exact_checked b bs
  refine ⟨r,?_,all⟩
  rw [draft_observes_full_finite_batch]
  exact h

end Yulang.I146.C701.Eager
