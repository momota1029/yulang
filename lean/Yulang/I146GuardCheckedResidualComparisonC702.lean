import Yulang.I146GuardCapturedReadbackC702
import Yulang.I146SingleLambdaLetTransportC702
import Yulang.I146GuardRealResidualC702

/-! Compare the existing residual constructor with real scoped guard
returns. No new exterior classifies or rejects an expression here.
A saved lambda's one use is separated from the general poly escape. -/
namespace Yulang.I146.C702.Guard

open Inference (Base)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I142.C677 (Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.EntryPoint (original)
open Yulang.I144.C690.Rejection (deferred_models)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I146.C700.Certified
open Yulang.I146.C701.Signed.Higher (knownSlices)

theorem let_and_direct_captured_lambda_have_equal_declarative_results (tag : Base) (out : Computation) :
    Declarative (Mixed.captured tag) out ↔ Declarative (Mixed.direct tag) out := by
  change Typing [] [] (.lam (.letE (.lam (Mixed.closureBody tag).embed)
        (.app (.var 1) (.var 0)))) out ↔
      Typing [] [] (.lam (.app (.var 0) (.lam (Mixed.closureBody tag).embed))) out
  rw [Typing.lam_iff,Typing.lam_iff]
  exact exists_congr fun root => exists_congr fun body => and_congr
    (single_saved_lambda_application_iff_direct [] [] root body (Mixed.closureBody tag).embed) Iff.rfl

theorem real_let_guard_has_one_exact_checked_scheme (tag : Base) :
    ∃ r : Readback (Port n), display (Mixed.captured tag) = some r ∧
      ∀ out, Declarative (Mixed.captured tag) out ↔ ∃ ρ, r.Up 1 ρ out := by
  obtain ⟨r,_,ordinary,got⟩ := Mixed.actual_direct_capture_returns_one_exact_scheme (n := n) tag
  exact ⟨r,got,fun out => (let_and_direct_captured_lambda_have_equal_declarative_results tag out).trans (ordinary out)⟩

theorem real_let_guard_return_compares_with_the_original_packet (tag : Base) :
    let p : Program 1 n := .ground (Mixed.captured tag)
    ∃ r : Readback (Port n), display (Mixed.captured tag) = some r ∧
      ∀ out, (original p).Holds () out ↔ ∃ ρ, r.Up 1 ρ out := by
  obtain ⟨r,got,all⟩ := real_let_guard_has_one_exact_checked_scheme (n := n) tag
  exact ⟨r,got,fun out => (deferred_models (original (.ground (Mixed.captured tag))) () out).trans (all out)⟩

theorem every_guard_chain_compares_with_the_original_packet (s : Nat) (bs : List Base) :
    let p : Program s n := .ground (Chain.source s bs)
    ∃ r : Readback (Port n), display (Chain.source s bs) = some r ∧
      ∀ out, (original p).Holds () out ↔ ∃ ρ, r.Up s ρ out := by
  obtain ⟨r,got,all⟩ := Chain.any_computed_guard_chain_returns_one_exact_checked_scheme (n := n) s bs
  exact ⟨r,got,fun out => (deferred_models (original (.ground (Chain.source s bs))) () out).trans (all out)⟩

theorem formerly_deferred_compound_guard_has_one_exact_actual_return :
    let i := Mixed.unionGuard
    let p : Program 1 1 := .ground i
    advance knownSlices p (prepare p) = prepare p ∧
      ∃ r : Readback (Port 1), Compound.compoundDisplay i = some r ∧
        ∀ out, (original p).Holds () out ↔ ∃ ρ, r.Up 1 ρ out := by
  have old := Mixed.compound_guard_keeps_the_actual_typed_residual
  obtain ⟨r,got,all⟩ :=
    Compound.one_compound_checked_scheme_covers_all_ordinary_results (n := 1) 1 .unit .bool .int
  exact ⟨old.2.1,r,got,fun out =>
    (deferred_models (original (.ground Mixed.unionGuard)) () out).trans (all out)⟩

end Yulang.I146.C702.Guard
