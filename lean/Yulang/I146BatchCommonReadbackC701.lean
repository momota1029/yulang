import Yulang.I146BatchActualReadbackC701

/-! Compare the arbitrary finite eager batch with the common existing
readback dispatcher; no special test is inserted into the producer. -/
namespace Yulang.I146.C701.Eager

open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Draft)
open Yulang.I146.C699.Local.Lexical (normalize normalizeInput normalizedDraft)
open Yulang.I146.C699.Local.Monomorphic (count restrictedDraft)
open Yulang.I146.C699.Local (closeWithValue)
open Yulang.I146.C700.Batch
open Yulang.I146.C700.Profile (dataFirst dataReadback)
open Yulang.I143.C687.CapturedBoth (runAST useAST)
open Yulang.I143.C689.CapturedBatch (tuple input index)
open Yulang.I144.C690.Fragment (Program)

theorem tuple_norm_keeps_source (uses : List Bool) :
    normalize signatures (tuple uses) = tuple uses := by
  induction uses with
  | nil => rfl
  | cons b tail ih =>
    have unchanged : normalize signatures (useAST (index b)) = useAST (index b) := by cases b <;> rfl
    simp only [tuple,normalize,unchanged,ih]

theorem each_use_mentions_saved_binding (bs : List Bool) :
    count 0 (tuple bs) = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have once : count 0 (useAST (index b)) = 1 := by cases b <;> rfl
    change count 0 (useAST (index b)) + count 0 (tuple bs) = (b::bs).length
    rw [once,ih,List.length_cons,Nat.add_comm]

theorem normalization_preserves_each_captured_use (b : Bool) (bs : List Bool) :
    normalizeInput (input (b::bs)) = input (b::bs) := by
  have no : (count 0 (tuple (b::bs)) == 0) = false := by
    rw [each_use_mentions_saved_binding]
    rfl
  have savedRhs : normalize signatures runAST = runAST := rfl
  unfold normalizeInput
  change {input (b::bs) with body := .lam (normalize signatures (.letE runAST (tuple (b::bs))))} = _
  simp only [normalize,no,Bool.false_and,Bool.false_eq_true,ite_false,savedRhs,tuple_norm_keeps_source]
  rfl

theorem normalized_draft_is_complete_for_batches (b : Bool) (bs : List Bool) :
    normalizedDraft (Program.ground (n := 1) (input (b::bs))) = some (materialized (b::bs)) := by
  change restrictedDraft (Program.ground (n := 1) (normalizeInput (input (b::bs)))) = _
  rw [normalization_preserves_each_captured_use]
  have blank : Yulang.I146.C698.Shared.Assembly.Ground.draft (n := 1) (input (b::bs)) = none := rfl
  simp only [restrictedDraft,blank,Option.orElse]
  exact draft_observes_full_finite_batch b bs

theorem source_data_lane_does_not_intercept_batch (b : Bool) (bs : List Bool) :
    dataReadback (n := 1) (input (b::bs)) = none := rfl

theorem common_draft_is_complete_for_batches (b : Bool) (bs : List Bool) :
    dataFirst (Program.ground (n := 1) (input (b::bs))) =
      checked [] (materialized (b::bs)).code := by
  simp only [dataFirst,source_data_lane_does_not_intercept_batch,Option.orElse,
    Yulang.I146.C700.Wide.display,Yulang.I146.C700.Wide.extendedDraft,
    Yulang.I146.C700.ProductCapture.productDraft,Yulang.I146.C700.BoolLedger.constrainedDraft,
    Yulang.I146.C699.Local.ClosedHigher.unifiedDraft,Yulang.I146.C699.Local.ScalarLambda.withScalarAbstraction,
    Yulang.I146.C699.Local.Seed.Covariant.covariantDraft,Yulang.I146.C699.Local.Seed.seedDraft,
    normalized_draft_is_complete_for_batches,bind,Option.bind_some,materialized]

theorem chosen_batch_scheme_preserves_every_typed_result (b : Bool) (bs : List Bool) :
    ∃ r : Readback (Port 1), dataFirst (Program.ground (n := 1) (input (b::bs))) = some r ∧
      ∀ out, Declarative (input (b::bs)) out ↔ ∃ ρ, r.Up 1 ρ out := by
  obtain ⟨r,got,all⟩ := materialized_exact_checked b bs
  rw [common_draft_is_complete_for_batches]
  exact ⟨r,got,all⟩

end Yulang.I146.C701.Eager
