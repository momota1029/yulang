import Yulang.I146FixedCallbackCommonReaderC703

/-! A structural readback of the same genuine residual with an
external raw head, plus a literal source regression where the
external request and one capture share a declaration. -/
namespace Yulang.I146.C703.FixedReader

open Core.PresenceGeneration (RowTerm)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I144.C690.Fragment (Program F expr)
open Yulang.I144.C695 (Receipt)
open Yulang.I144.C695.FamilyHandoff (start run fixed_family authentic_models)
open Yulang.I145.C696.Readback (rowSlots)
open Yulang.I146.C698.Shared (Readback Name)
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I146.C698.Shared.IR (flatten)
open Yulang.I146.C701.FamilyData (Expr)
open Yulang.I146.C703.ProgramReader (Published)
open Yulang.I146.C703.Masks.Callback (Trace)
open Yulang.I146.C703.Masks.Fixed (dataNode input pairDraft)

variable {n : Nat} {table : List (SymbolicCenter.Ref n)}

theorem real_resume_compares_to_the_checked_scheme_even_with_an_external_raw_effect
    (p : Trace table) (e : Expr table) (effect : flatten (dataNode e).effects ≠ [])
    (consistent : Capture.Scope.consistent table = true) :
    let i : Program 1 n := .family (input p e)
    ∃ (actual : Receipt i) (shown : Readback (Port n)),
      start (input p e) = .deferred actual.before ∧
      run (input p e) = .resumed actual ∧ read i = some shown ∧
      ∀ v out, (actual.before.Holds v out ↔ Published i v shown out) ∧
        (actual.plan.Up v out ↔ Published i v shown out) := by
  have inside : F (Program.family (s := 1) (input p e)) := by
    change ((expr table.length [.ordinary] false p.ast && expr table.length [.ordinary] false e.ast) &&
      Capture.Scope.consistent table) = true
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨MaskedReader.masked_callback_trace_is_a_valid_resolved_source p,
        Capture.Scope.data_in_scope_in_any_context e _⟩,consistent⟩
  obtain ⟨actual,resumed,first,_⟩ := fixed_family (input p e) inside
  obtain ⟨shown,got,all⟩ := a_callback_with_concurrent_raw_data_uses_the_same_checker p e effect
  refine ⟨actual,shown,first,resumed,got,fun v out => ?_⟩
  have eq := (Yulang.I144.C690.Rejection.deferred_models actual.before v out).trans (all v out)
  exact ⟨eq,((authentic_models (input p e) actual resumed).2 v out).symm.trans eq⟩

def externalRequest : Expr MaskedReader.twoDistinctAtOneCenter := .request 0 ⟨71,0⟩ rfl

def latent {n : Nat} (d : Yulang.I146.C698.Shared.Assembly.Draft n) : RowTerm (Name (Port n)) :=
  match d.code.ty with
  | .arrow _ _ _ e => e
  | _ => .empty

theorem sibling_request_of_a_handled_identity_stays_a_raw_result_head :
    let p := MaskedReader.previousMixedShape
    let d := pairDraft p externalRequest (.join (.var (.operation 71)) .empty)
    Masks.Fixed.draft MaskedReader.twoDistinctAtOneCenter (input p externalRequest).ast = some d ∧
      Name.operation 71 ∈ rowSlots (latent d) ∧ Name.visible 71 ∉ rowSlots (latent d) := by
  dsimp only
  refine ⟨Masks.Fixed.direct_pair_emits_the_fixed_and_formal_draft _ _ _ rfl,?_,?_⟩
  · exact List.mem_cons_self
  · intro seen
    change Name.visible 71 ∈ [Name.operation 71,Name.param (Port.tail (n := 1))] at seen
    exact (List.mem_cons.mp seen).elim (fun h => by cases h)
      (fun h => by cases List.mem_singleton.mp h)

theorem sibling_request_control_also_has_a_checked_public_result_through_the_common_reader :
    Exact (Program.family (s := 1) (input MaskedReader.previousMixedShape externalRequest)) :=
  a_callback_with_concurrent_raw_data_uses_the_same_checker _ _ (by intro impossible; cases impossible)

end Yulang.I146.C703.FixedReader
